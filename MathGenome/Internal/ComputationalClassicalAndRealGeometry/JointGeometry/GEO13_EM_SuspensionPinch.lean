import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM_SuspensionPinch
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory Set Topology
open scoped unitInterval
open JointGeometry.Spectra.Specs JointGeometry.Homology.Specs
open JointGeometry.EMSpaces.Specs JointGeometry.EM.Specs
open P202.Cellular
open JointGeometry.SpaceCofibers.Specs (pullback)

universe u

namespace JointGeometry.EM.SuspensionPinch

open private pullback_comp_apply pullback_id_apply pullback_homotopic
  cellPartialEquiv cellPartialEquiv_open
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

private abbrev pointSpace : BasedSpace.{u} := based (PUnit.{u + 1}) PUnit.unit

private local instance : DiscreteTopology pointSpace.{u} :=
  discreteTopology_bot _

private def pointCW : BasedCW.{u} where
  toBasedSpace := pointSpace
  hausdorff := inferInstanceAs (T2Space pointSpace)
  cells := Topology.CWComplex.ofDiscreteTopology
  pointCell := by
    refine ⟨⟨pointSpace.point, mem_univ _⟩, ?_⟩
    rw [Topology.RelCWComplex.openCell_zero_eq_singleton]
    rfl

private theorem pointCohomology (D : Family.{u}) (n : ℕ) :
    Subsingleton (reducedHC F₂ pointCW.{u}.space n) := by
  obtain ⟨e, _⟩ := D.represents n pointCW
  have : Subsingleton (basedHomotopyClasses pointCW.{u}.toBasedSpace (D.K n).toBasedSpace) := by
    constructor
    intro a b
    refine Quotient.inductionOn₂ a b fun f g => ?_
    have hfg : f = g := by
      apply BasedMap.ext
      intro x
      have hx : x = pointCW.{u}.point := by cases x; rfl
      rw [hx, f.point_eq, g.point_eq]
    rw [hfg]
  exact e.symm.injective.subsingleton

private theorem pullback_const (D : Family.{u}) (n : ℕ) (A B : BasedSpace.{u})
    (v : reducedHC F₂ B.space n) : pullback F₂ n (BasedMap.const A B) v = 0 := by
  have h : BasedMap.const A B =
      (BasedMap.const pointCW.toBasedSpace B).comp (BasedMap.const A pointCW.toBasedSpace) :=
    BasedMap.ext fun _ => rfl
  rw [h, pullback_comp_apply]
  have := pointCohomology D n
  rw [show pullback F₂ n (BasedMap.const pointCW.toBasedSpace B) v = 0 from
    Subsingleton.elim _ _, map_zero]

open private quotientCWStructure collapse_openCell_point
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW

private def side {A : Type u} (b : Bool) : A → A ⊕ A :=
  match b with
  | false => Sum.inl
  | true => Sum.inr

private theorem side_embedding {A : Type u} [TopologicalSpace A] (b : Bool) :
    IsEmbedding (side (A := A) b) := by
  cases b
  · exact IsEmbedding.inl
  · exact IsEmbedding.inr

private theorem side_eq {A : Type u} {b d : Bool} {x y : A}
    (h : side b x = side d y) : b = d ∧ x = y := by
  cases b <;> cases d <;> simp_all [side]

@[instance_reducible] private def sumCells (A : Type u) [TopologicalSpace A] [CellStructure A] :
    CellStructure (A ⊕ A) where
  Cell n := Bool × Cell A n
  characteristic n c :=
    (⟨side c.1, (side_embedding c.1).continuous⟩ : C(A, A ⊕ A)).comp
      (characteristic A n c.2)

section SumCells

variable {A : Type u} [TopologicalSpace A] [CWStructure A]
local instance : CellStructure (A ⊕ A) := sumCells A

private theorem sumOpen (n : ℕ) (b : Bool) (c : Cell A n) :
    openCell (A ⊕ A) n (b,c) = side b '' openCell A n c :=
  range_comp (side b) (interiorMap A n c)

private theorem sumClosed (n : ℕ) (b : Bool) (c : Cell A n) :
    closedCell (A ⊕ A) n (b,c) = side b '' closedCell A n c :=
  range_comp (side b) (characteristic A n c)

@[instance_reducible] private def sumCW : CWStructure (A ⊕ A) := by
  classical
  letI : T2Space A := CWStructure.hausdorff
  refine P202.Topology.cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_
  · rintro n ⟨b,c⟩
    exact (side_embedding b).comp (CWStructure.interior_embedding n c)
  · rintro ⟨n,b,c⟩ _ ⟨m,d,e⟩ _ h
    change Disjoint (openCell (A ⊕ A) n (b,c)) (openCell (A ⊕ A) m (d,e))
    rw [sumOpen, sumOpen]
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    obtain ⟨rfl,rfl⟩ := side_eq he
    have he' : (⟨n,c⟩ : Σ m, Cell A m) = ⟨m,e⟩ :=
      P202.Topology.CellularApproximation.cellIndex_unique hx hy
    cases he'
    exact h rfl
  · apply eq_univ_of_forall
    have cover (b : Bool) (x : A) :
        side b x ∈ ⋃ (n : ℕ) (c : Cell (A ⊕ A) n), openCell (A ⊕ A) n c := by
      have h : x ∈ ⋃ (n : ℕ) (c : Cell A n), openCell A n c := by
        rw [CWStructure.cover]
        exact mem_univ _
      obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨n,(b,c),by rw [sumOpen]; exact mem_image_of_mem _ hc⟩
    rintro (x | x)
    · exact cover false x
    · exact cover true x
  · rintro n ⟨b,c⟩ x _
    have hx := CWStructure.boundary_lands n c (mem_univ x)
    obtain ⟨m,hm,hd⟩ := mem_iUnion₂.mp hx
    obtain ⟨e,he⟩ := mem_iUnion.mp hd
    refine mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨(b,e),?_⟩⟩
    rw [sumOpen]
    exact mem_image_of_mem _ he
  · rintro n ⟨b,c⟩
    obtain ⟨F,hF⟩ := CWStructure.closure_finite n c
    let g : (Σ m, Cell A m) → (Σ m, Cell (A ⊕ A) m) := fun d => ⟨d.1,b,d.2⟩
    refine ⟨F.image g, ?_⟩
    rw [sumClosed]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨d,hd,he⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion₂.mpr ⟨g d,Finset.mem_image_of_mem g hd,by
      change side b x ∈ openCell (A ⊕ A) d.1 (b,d.2)
      rw [sumOpen]
      exact mem_image_of_mem _ he⟩
  · intro B
    constructor
    · intro h n c
      exact h.preimage (characteristic (A ⊕ A) n c).continuous
    · intro h
      have hb (b : Bool) : IsClosed (side b ⁻¹' B) := by
        apply (CWStructure.weak_topology _).mpr
        intro n c
        exact h n (b,c)
      exact isClosed_sum_iff.mpr ⟨hb false, hb true⟩

private theorem wedgeVertices (x : A) (hx : x ∈ skeleton A 0) :
    letI := sumCW (A := A)
    ∃ B : Subcomplex (A ⊕ A), B.carrier = {Sum.inl x, Sum.inr x} := by
  classical
  let := sumCW (A := A)
  let : T2Space A := CWStructure.hausdorff
  let S : Set (A ⊕ A) := {Sum.inl x, Sum.inr x}
  obtain ⟨n,hn,c,hc⟩ : ∃ (n : ℕ) (_ : (n : ℤ) ≤ 0), ∃ c : Cell A n, x ∈ openCell A n c := by
    simpa only [skeleton, mem_iUnion] using hx
  have hn' : n = 0 := by omega
  subst n
  have hc' : openCell A 0 c = {x} := by
    obtain ⟨z,hz⟩ := hc
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      rw [Subsingleton.elim w z, hz]
      exact mem_singleton _
    · intro hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨z,hz⟩
  have hcell (b : Bool) : openCell (A ⊕ A) 0 (b,c) = {side b x} := by
    rw [sumOpen, hc', image_singleton]
  have hmem : ∀ y ∈ S, y ∈ ⋃ (m : ℕ)
      (d : {d : Cell (A ⊕ A) m // openCell (A ⊕ A) m d ⊆ S}), openCell (A ⊕ A) m d.1 := by
    have hs (b : Bool) : side b x ∈ S := by cases b <;> simp [S, side]
    have hb (b : Bool) : side b x ∈ ⋃ (m : ℕ)
        (d : {d : Cell (A ⊕ A) m // openCell (A ⊕ A) m d ⊆ S}), openCell (A ⊕ A) m d.1 :=
      mem_iUnion₂.mpr ⟨0,⟨(b,c),by rw [hcell, singleton_subset_iff]; exact hs b⟩,
        by rw [hcell]; exact mem_singleton _⟩
    intro y hy
    rcases (show y = Sum.inl x ∨ y = Sum.inr x from hy) with rfl | rfl
    · exact hb false
    · exact hb true
  refine ⟨⟨fun n => {c | openCell (A ⊕ A) n c ⊆ S}, ?_⟩, ?_⟩
  · intro n d hd y hy
    exact hmem y (closure_minimal hd (isClosed_singleton.union isClosed_singleton) hy)
  · apply Subset.antisymm ?_ hmem
    intro y hy
    obtain ⟨_,d,hd⟩ := mem_iUnion₂.mp hy
    exact d.2 hd

end SumCells

private def wedgeBase (Y : BasedSpace.{u}) : Set (Y ⊕ Y) :=
  {Sum.inl Y.point, Sum.inr Y.point}

private def wedgeSetoid (Y : BasedSpace.{u}) : Setoid (Y ⊕ Y) where
  r a b := a = b ∨ (a ∈ wedgeBase Y ∧ b ∈ wedgeBase Y)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ And.symm), by
      intro a b c h k
      rcases h with rfl | ⟨ha,hb⟩
      · exact k
      rcases k with rfl | ⟨_,hc⟩
      · exact Or.inr ⟨ha,hb⟩
      · exact Or.inr ⟨ha,hc⟩⟩

private def wedgeModel (Y : BasedSpace.{u}) : BasedSpace.{u} :=
  based (Quotient (wedgeSetoid Y)) (Quotient.mk _ (Sum.inl Y.point))

private abbrev wedgeMk (Y : BasedSpace.{u}) : Y ⊕ Y → wedgeModel Y := Quotient.mk _

private theorem wedgeMk_point (Y : BasedSpace.{u}) {a : Y ⊕ Y} (ha : a ∈ wedgeBase Y) :
    wedgeMk Y a = (wedgeModel Y).point :=
  Quotient.sound (Or.inr ⟨ha, Or.inl rfl⟩)

private def wedgeLeft (Y : BasedSpace.{u}) : BasedMap Y (wedgeModel Y) :=
  ⟨⟨fun x => wedgeMk Y (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩, rfl⟩

private def wedgeRight (Y : BasedSpace.{u}) : BasedMap Y (wedgeModel Y) :=
  ⟨⟨fun x => wedgeMk Y (Sum.inr x), continuous_quot_mk.comp continuous_inr⟩,
    wedgeMk_point Y (Or.inr rfl)⟩

private def wedgeFold {Y Z : BasedSpace.{u}} (f g : BasedMap Y Z) :
    BasedMap (wedgeModel Y) Z where
  hom := ⟨Quotient.lift (Sum.elim f g) (by
    have hp : ∀ a ∈ wedgeBase Y, Sum.elim f g a = Z.point := by
      intro a ha
      rcases (show a = Sum.inl Y.point ∨ a = Sum.inr Y.point from ha) with rfl | rfl
      · exact f.point_eq
      · exact g.point_eq
    intro a b h
    rcases (show a = b ∨ _ from h) with rfl | ⟨ha,hb⟩
    · rfl
    · exact (hp a ha).trans (hp b hb).symm),
    continuous_quot_lift _ (f.hom.continuous.sumElim g.hom.continuous)⟩
  point_eq := f.point_eq

private abbrev wedgePr₁ (Y : BasedSpace.{u}) :=
  wedgeFold (BasedMap.id Y) (BasedMap.const Y Y)

private abbrev wedgePr₂ (Y : BasedSpace.{u}) :=
  wedgeFold (BasedMap.const Y Y) (BasedMap.id Y)

private theorem wedgeHausdorff (Y : BasedSpace.{u}) [T2Space Y] :
    T2Space (wedgeModel Y) := by
  apply T2Space.of_injective_continuous
    (f := fun z => (wedgePr₁ Y z, wedgePr₂ Y z))
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    rintro (x | x) (y | y) h
    · have hxy : x = y := congrArg Prod.fst h
      rw [hxy]
    · have hx : x = Y.point := congrArg Prod.fst h
      have hy : Y.point = y := congrArg Prod.snd h
      exact Quotient.sound (Or.inr ⟨Or.inl (congrArg Sum.inl hx), Or.inr (congrArg Sum.inr hy.symm)⟩)
    · have hx : x = Y.point := congrArg Prod.snd h
      have hy : Y.point = y := congrArg Prod.fst h
      exact Quotient.sound (Or.inr ⟨Or.inr (congrArg Sum.inr hx), Or.inl (congrArg Sum.inl hy.symm)⟩)
    · have hxy : x = y := congrArg Prod.snd h
      rw [hxy]
  · exact (wedgePr₁ Y).hom.continuous.prodMk (wedgePr₂ Y).hom.continuous

private def wedgeCW (Y : BasedCW.{u}) : BasedCW.{u} := by
  let V := JointGeometry.SpaceCofibers.basedCellular Y
  letI : CWStructure Y.toBasedSpace := V.cellular
  letI : CWStructure (Y.toBasedSpace ⊕ Y.toBasedSpace) := sumCW
  letI : T2Space Y.toBasedSpace := Y.hausdorff
  letI := wedgeHausdorff Y.toBasedSpace
  let hex := wedgeVertices Y.point V.vertex
  let A := hex.choose
  have hA := hex.choose_spec
  let Z := wedgeModel Y.toBasedSpace
  let q := wedgeMk Y.toBasedSpace
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hf a b (h : q a = q b) : a = b ∨ (a ∈ A.carrier ∧ b ∈ A.carrier) := by
    rw [hA]
    exact Quotient.exact h
  have hp : ∀ x ∈ A.carrier, q x = Z.point := by
    rw [hA]
    exact fun _ hx => wedgeMk_point _ hx
  have hne : A.carrier.Nonempty := ⟨Sum.inl Y.point, hA.symm ▸ Or.inl rfl⟩
  letI := quotientCWStructure A q Z.point hq hf hp hne
  refine ⟨Z, inferInstance, JointGeometry.EMSpaces.cwComplexOfCellStructure Z.point, ?_⟩
  refine ⟨Sum.inr ⟨rfl⟩, ?_⟩
  change Z.point ∈ cellPartialEquiv Z.point 0 (Sum.inr ⟨rfl⟩) ''
    Metric.ball 0 1
  rw [cellPartialEquiv_open,
    collapse_openCell_point A q Z.point hq.continuous]
  exact mem_singleton _

private theorem glueWedgeHomotopies {Y Z : BasedSpace.{u}}
    (f g : BasedMap (wedgeModel Y) Z)
    (h₁ : (f.comp (wedgeLeft Y)).hom.HomotopicRel (g.comp (wedgeLeft Y)).hom {Y.point})
    (h₂ : (f.comp (wedgeRight Y)).hom.HomotopicRel (g.comp (wedgeRight Y)).hom {Y.point}) :
    f.hom.HomotopicRel g.hom {(wedgeModel Y).point} := by
  obtain ⟨H₁⟩ := h₁
  obtain ⟨H₂⟩ := h₂
  let R : C(I × (Y ⊕ Y), Z) :=
    ⟨fun p => p.2.elim (fun y => H₁ (p.1,y)) (fun y => H₂ (p.1,y)), by
      convert ((H₁.continuous.sumElim H₂.continuous).comp
        (Homeomorph.prodSumDistrib (X := I) (Y := Y) (Z := Y)).continuous) using 1
      funext p
      rcases p with ⟨t, y | y⟩ <;> rfl⟩
  have hbase (t : I) (a : Y ⊕ Y) (ha : a ∈ wedgeBase Y) : R (t,a) = Z.point := by
    rcases (show a = Sum.inl Y.point ∨ a = Sum.inr Y.point from ha) with rfl | rfl
    · exact (H₁.eq_fst t (mem_singleton _)).trans (f.comp (wedgeLeft Y)).point_eq
    · exact (H₂.eq_fst t (mem_singleton _)).trans (f.comp (wedgeRight Y)).point_eq
  let H := liftInterval (r := (wedgeSetoid Y).r) R (fun t a b h => by
    rcases (show a = b ∨ _ from h) with rfl | ⟨ha,hb⟩
    · rfl
    · exact (hbase t a ha).trans (hbase t b hb).symm)
  refine ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    refine Quotient.inductionOn z ?_
    rintro (y | y)
    · exact H₁.apply_zero y
    · exact H₂.apply_zero y
  · intro z
    refine Quotient.inductionOn z ?_
    rintro (y | y)
    · exact H₁.apply_one y
    · exact H₂.apply_one y
  · intro t z hz
    rw [mem_singleton_iff.mp hz]
    exact (hbase t (Sum.inl Y.point) (Or.inl rfl)).trans f.point_eq.symm

private structure Pinch (Y : BasedCW.{u}) where
  W : BasedCW.{u}
  j₁ : BasedMap Y.toBasedSpace W.toBasedSpace
  j₂ : BasedMap Y.toBasedSpace W.toBasedSpace
  p₁ : BasedMap W.toBasedSpace Y.toBasedSpace
  p₂ : BasedMap W.toBasedSpace Y.toBasedSpace
  c : BasedMap Y.toBasedSpace W.toBasedSpace
  p₁j₁ : p₁.comp j₁ = BasedMap.id _
  p₂j₂ : p₂.comp j₂ = BasedMap.id _
  p₁j₂ : p₁.comp j₂ = BasedMap.const _ _
  p₂j₁ : p₂.comp j₁ = BasedMap.const _ _
  p₁c : (p₁.comp c).hom.HomotopicRel (BasedMap.id _).hom {Y.point}
  p₂c : (p₂.comp c).hom.HomotopicRel (BasedMap.id _).hom {Y.point}
  glueHomotopies : ∀ {K : BasedSpace.{u}} (f g : BasedMap W.toBasedSpace K),
    (f.comp j₁).hom.HomotopicRel (g.comp j₁).hom {Y.point} →
    (f.comp j₂).hom.HomotopicRel (g.comp j₂).hom {Y.point} →
    f.hom.HomotopicRel g.hom {W.point}

private theorem Pinch.restrictions_injective {Y : BasedCW.{u}} (G : Pinch Y)
    (D : Family.{u}) (n : ℕ) :
    Function.Injective (fun v : reducedHC F₂ G.W.space n =>
      (pullback F₂ n G.j₁ v, pullback F₂ n G.j₂ v)) := by
  obtain ⟨eW, hW⟩ := D.represents n G.W
  obtain ⟨eY, hY⟩ := D.represents n Y
  intro v w h
  obtain ⟨a, rfl⟩ := eW.surjective v
  obtain ⟨b, rfl⟩ := eW.surjective w
  revert h
  refine Quotient.inductionOn₂ a b fun f g h => ?_
  apply congrArg eW
  apply Quotient.sound
  apply G.glueHomotopies f g
  · suffices hh : (Quotient.mk _ (f.comp G.j₁) : basedHomotopyClasses
          Y.toBasedSpace (D.K n).toBasedSpace) = Quotient.mk _ (g.comp G.j₁) by
      exact Quotient.exact hh
    apply eY.injective
    rw [hY, hY, pullback_comp_apply, pullback_comp_apply, ← hW, ← hW]
    exact congrArg Prod.fst h
  · suffices hh : (Quotient.mk _ (f.comp G.j₂) : basedHomotopyClasses
          Y.toBasedSpace (D.K n).toBasedSpace) = Quotient.mk _ (g.comp G.j₂) by
      exact Quotient.exact hh
    apply eY.injective
    rw [hY, hY, pullback_comp_apply, pullback_comp_apply, ← hW, ← hW]
    exact congrArg Prod.snd h

private local instance representedGroup [P : Preadditive stableCategory.{u}]
    (E H : ConvenientSpectrum.{u}) (q : ℤ) : AddCommGroup (representedCohomology E H q) :=
  P.homGroup (stableLocalization.obj E) (stableLocalization.obj (convenientShift q H))

private theorem Pinch.comparison_additive (D : Family.{u}) (e : Comparison D)
    (he : IsOrdinaryComparison D e) (P : Preadditive stableCategory.{u})
    (Y : BasedCW.{u}) (G : Pinch Y) (n : ℕ) :
    letI : Preadditive stableCategory.{u} := P
    ∀ x y : representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) n,
      e Y n (x + y) = e Y n x + e Y n y := by
  let : Preadditive stableCategory.{u} := P
  intro x y
  let s {A B : BasedCW.{u}} (f : BasedMap A.toBasedSpace B.toBasedSpace)
      (v : representedCohomology (convenientSuspensionSpectrum B) (spectrum D) n) :
      representedCohomology (convenientSuspensionSpectrum A) (spectrum D) n :=
    stableLocalization.map (suspensionSpectrumMap f) ≫ v
  have hs {A B : BasedCW.{u}} (f : BasedMap A.toBasedSpace B.toBasedSpace) (v w) :
      s f (v + w) = s f v + s f w := Preadditive.comp_add _ _ _ _ _ _
  have hnat {A B : BasedCW.{u}} (f : BasedMap A.toBasedSpace B.toBasedSpace) (v) :
      e A n (s f v) = pullback F₂ n f (e B n v) := he.2.1 f n v
  have hdiag {p : BasedMap G.W.toBasedSpace Y.toBasedSpace}
      {j : BasedMap Y.toBasedSpace G.W.toBasedSpace}
      (h : p.comp j = BasedMap.id _) (v) : s j (s p v) = v := by
    apply (e Y n).injective
    rw [hnat, hnat, ← pullback_comp_apply, h, pullback_id_apply]
  have hzero {p : BasedMap G.W.toBasedSpace Y.toBasedSpace}
      {j : BasedMap Y.toBasedSpace G.W.toBasedSpace}
      (h : p.comp j = BasedMap.const _ _) (v) : s j (s p v) = 0 := by
    apply (e Y n).injective
    rw [hnat, hnat, ← pullback_comp_apply, h, pullback_const D]
    have hv : e Y n 0 = 0 := by
      let f := BasedMap.const Y.toBasedSpace Y.toBasedSpace
      have hh := hnat f (0 : representedCohomology
        (convenientSuspensionSpectrum Y) (spectrum D) n)
      have hz : s f 0 = 0 := Limits.comp_zero (C := stableCategory)
      rwa [hz, pullback_const D] at hh
    exact hv.symm
  have hc {p : BasedMap G.W.toBasedSpace Y.toBasedSpace}
      (h : (p.comp G.c).hom.HomotopicRel (BasedMap.id _).hom {Y.point}) (v) :
      s G.c (s p v) = v := by
    apply (e Y n).injective
    rw [hnat, hnat, ← pullback_comp_apply, pullback_homotopic h.homotopic, pullback_id_apply]
  have hw : e G.W n (s G.p₁ x + s G.p₂ y) =
      pullback F₂ n G.p₁ (e Y n x) + pullback F₂ n G.p₂ (e Y n y) := by
    have h1 : pullback F₂ n G.j₁ (e G.W n (s G.p₁ x + s G.p₂ y)) =
        pullback F₂ n G.j₁ (pullback F₂ n G.p₁ (e Y n x) + pullback F₂ n G.p₂ (e Y n y)) := by
      rw [← hnat, hs, hdiag G.p₁j₁, hzero G.p₂j₁, add_zero, map_add,
        ← pullback_comp_apply, ← pullback_comp_apply, G.p₁j₁, G.p₂j₁, pullback_id_apply,
        pullback_const D, add_zero]
    have h2 : pullback F₂ n G.j₂ (e G.W n (s G.p₁ x + s G.p₂ y)) =
        pullback F₂ n G.j₂ (pullback F₂ n G.p₁ (e Y n x) + pullback F₂ n G.p₂ (e Y n y)) := by
      rw [← hnat, hs, hzero G.p₁j₂, hdiag G.p₂j₂, zero_add, map_add,
        ← pullback_comp_apply, ← pullback_comp_apply, G.p₁j₂, G.p₂j₂, pullback_id_apply,
        pullback_const D, zero_add]
    exact G.restrictions_injective D n (Prod.ext h1 h2)
  calc
    e Y n (x + y) = e Y n (s G.c (s G.p₁ x + s G.p₂ y)) := by
      rw [hs, hc G.p₁c, hc G.p₂c]
    _ = e Y n x + e Y n y := by
      rw [hnat, hw, map_add, ← pullback_comp_apply, ← pullback_comp_apply,
        pullback_homotopic G.p₁c.homotopic, pullback_homotopic G.p₂c.homotopic,
        pullback_id_apply, pullback_id_apply]

private def leftTime (t : I) : I :=
  ⟨min (2 * (t : ℝ)) 1, le_min (mul_nonneg (by norm_num) t.2.1) zero_le_one, min_le_right _ _⟩

private def rightTime (t : I) : I :=
  ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩

private theorem continuous_leftTime : Continuous leftTime :=
  ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _

private theorem continuous_rightTime : Continuous rightTime :=
  (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
    continuous_const).subtype_mk _

private theorem leftTime_zero : leftTime 0 = 0 := Subtype.ext (by norm_num [leftTime])
private theorem rightTime_zero : rightTime 0 = 0 := Subtype.ext (by norm_num [rightTime])
private theorem leftTime_one : leftTime 1 = 1 := Subtype.ext (by norm_num [leftTime])
private theorem rightTime_one : rightTime 1 = 1 := Subtype.ext (by norm_num [rightTime])

private theorem leftTime_of_ge (t : I) (h : (1 / 2 : ℝ) ≤ t) : leftTime t = 1 :=
  Subtype.ext (min_eq_right (by linarith))

private theorem rightTime_of_le (t : I) (h : (t : ℝ) ≤ 1 / 2) : rightTime t = 0 :=
  Subtype.ext (max_eq_right (by linarith))

private def pinchMap (X : BasedSpace.{u}) :
    BasedMap (suspension X) (wedgeModel (suspension X)) := by
  classical
  let Y := suspension X
  let l (p : I × X) := wedgeLeft Y (suspMk X (leftTime p.1) p.2)
  let r (p : I × X) := wedgeRight Y (suspMk X (rightTime p.1) p.2)
  have hl : Continuous l := (wedgeLeft Y).hom.continuous.comp
    ((continuous_suspMk X).comp ((continuous_leftTime.comp continuous_fst).prodMk continuous_snd))
  have hr : Continuous r := (wedgeRight Y).hom.continuous.comp
    ((continuous_suspMk X).comp ((continuous_rightTime.comp continuous_fst).prodMk continuous_snd))
  have hl' (t : I) (x : X) (h : leftTime t = 0 ∨ leftTime t = 1 ∨ x = X.point) :
      l (t,x) = (wedgeModel Y).point :=
    (congrArg (wedgeLeft Y) (suspMk_eq_point h)).trans (wedgeLeft Y).point_eq
  have hr' (t : I) (x : X) (h : rightTime t = 0 ∨ rightTime t = 1 ∨ x = X.point) :
      r (t,x) = (wedgeModel Y).point :=
    (congrArg (wedgeRight Y) (suspMk_eq_point h)).trans (wedgeRight Y).point_eq
  let f : C(I × X, wedgeModel Y) :=
    ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then l p else r p,
      hl.if_le hr (continuous_subtype_val.comp continuous_fst) continuous_const (by
        rintro ⟨t,x⟩ ht
        exact (hl' t x (Or.inr (Or.inl (leftTime_of_ge t ht.ge)))).trans
          (hr' t x (Or.inl (rightTime_of_le t ht.le))).symm)⟩
  refine suspDesc f ?_
  rintro ⟨t,x⟩ (rfl | rfl | rfl)
  · change (if ((0 : I) : ℝ) ≤ 1 / 2 then l (0,x) else r (0,x)) = _
    split
    · exact hl' 0 x (Or.inl leftTime_zero)
    · exact hr' 0 x (Or.inl rightTime_zero)
  · change (if ((1 : I) : ℝ) ≤ 1 / 2 then l (1,x) else r (1,x)) = _
    split
    · exact hl' 1 x (Or.inr (Or.inl leftTime_one))
    · exact hr' 1 x (Or.inr (Or.inl rightTime_one))
  · change (if (t : ℝ) ≤ 1 / 2 then l (t,X.point) else r (t,X.point)) = _
    split
    · exact hl' t X.point (Or.inr (Or.inr rfl))
    · exact hr' t X.point (Or.inr (Or.inr rfl))

private def interpolateTime (r : I → I) (s t : I) : I :=
  ⟨(1 - (s : ℝ)) * (r t : ℝ) + (s : ℝ) * (t : ℝ),
    show (1 - (s : ℝ)) • (r t : ℝ) + (s : ℝ) • (t : ℝ) ∈ I from
      convex_Icc _ _ (r t).2 t.2 (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel _ _)⟩

private theorem pinchProjectionHomotopy (X : BasedSpace.{u})
    (r : I → I) (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    (p : BasedMap (suspension X) (suspension X))
    (hp : ∀ t x, p (suspMk X t x) = suspMk X (r t) x) :
    p.hom.HomotopicRel (BasedMap.id _).hom {(suspension X).point} := by
  have hc : Continuous (fun z : I × (I × X) => interpolateTime r z.1 z.2.1) := by
    apply Continuous.subtype_mk
    change Continuous (fun z : I × (I × X) =>
      (1 - (z.1 : ℝ)) * (r z.2.1 : ℝ) + (z.1 : ℝ) * (z.2.1 : ℝ))
    fun_prop
  let H₀ : C(I × (I × X), suspension X) :=
    ⟨fun z => suspMk X (interpolateTime r z.1 z.2.1) z.2.2,
      (continuous_suspMk X).comp (hc.prodMk (continuous_snd.comp continuous_snd))⟩
  have hfix (s : I) (t : I) (x : X) (h : t = 0 ∨ t = 1 ∨ x = X.point) :
      H₀ (s,(t,x)) = (suspension X).point := by
    rcases h with rfl | rfl | rfl
    · exact suspMk_eq_point (Or.inl (Subtype.ext (by simp [interpolateTime, hr₀])))
    · exact suspMk_eq_point (Or.inr (Or.inl (Subtype.ext (by simp [interpolateTime, hr₁]))))
    · exact suspMk_eq_point (Or.inr (Or.inr rfl))
  let H := liftInterval (r := collapseRel fun a : I × X =>
      a.1 = 0 ∨ a.1 = 1 ∨ a.2 = X.point) H₀ (fun s a b h =>
    (hfix s a.1 a.2 h.1).trans (hfix s b.1 b.2 h.2).symm)
  refine ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro a
    refine Quot.inductionOn a fun ⟨t,x⟩ => ?_
    change suspMk X (interpolateTime r 0 t) x = p (suspMk X t x)
    rw [hp, show interpolateTime r 0 t = r t from Subtype.ext (by simp [interpolateTime])]
  · intro a
    refine Quot.inductionOn a fun ⟨t,x⟩ => ?_
    change suspMk X (interpolateTime r 1 t) x = suspMk X t x
    rw [show interpolateTime r 1 t = t from Subtype.ext (by simp [interpolateTime])]
  · intro s a ha
    rw [mem_singleton_iff.mp ha]
    exact (hfix s 0 X.point (Or.inl rfl)).trans p.point_eq.symm

private theorem pinch_left (X : BasedSpace.{u}) :
    ((wedgePr₁ (suspension X)).comp (pinchMap X)).hom.HomotopicRel
      (BasedMap.id _).hom {(suspension X).point} := by
  apply pinchProjectionHomotopy X leftTime continuous_leftTime leftTime_zero leftTime_one
  intro t x
  change wedgePr₁ (suspension X)
      (if (t : ℝ) ≤ 1 / 2 then wedgeLeft _ (suspMk X (leftTime t) x)
        else wedgeRight _ (suspMk X (rightTime t) x)) = _
  split
  · rfl
  · rename_i h
    exact (suspMk_eq_point (Or.inr (Or.inl (leftTime_of_ge t (le_of_not_ge h))))).symm

private theorem pinch_right (X : BasedSpace.{u}) :
    ((wedgePr₂ (suspension X)).comp (pinchMap X)).hom.HomotopicRel
      (BasedMap.id _).hom {(suspension X).point} := by
  apply pinchProjectionHomotopy X rightTime continuous_rightTime rightTime_zero rightTime_one
  intro t x
  change wedgePr₂ (suspension X)
      (if (t : ℝ) ≤ 1 / 2 then wedgeLeft _ (suspMk X (leftTime t) x)
        else wedgeRight _ (suspMk X (rightTime t) x)) = _
  split
  · rename_i h
    exact (suspMk_eq_point (Or.inl (rightTime_of_le t h))).symm
  · rfl

private def suspensionPinch (X : BasedSpace.{u}) (Y : BasedCW.{u})
    (h : Y.toBasedSpace = suspension X) : Pinch Y where
  W := wedgeCW Y
  j₁ := wedgeLeft Y.toBasedSpace
  j₂ := wedgeRight Y.toBasedSpace
  p₁ := wedgePr₁ Y.toBasedSpace
  p₂ := wedgePr₂ Y.toBasedSpace
  c := cast (congrArg (fun S => BasedMap S (wedgeModel S)) h.symm) (pinchMap X)
  p₁j₁ := BasedMap.ext fun _ => rfl
  p₂j₂ := BasedMap.ext fun _ => rfl
  p₁j₂ := BasedMap.ext fun _ => rfl
  p₂j₁ := BasedMap.ext fun _ => rfl
  p₁c := by
    have transport (Z : BasedSpace.{u}) (hz : Z = suspension X) :
        ((wedgePr₁ Z).comp
          (cast (congrArg (fun S => BasedMap S (wedgeModel S)) hz.symm) (pinchMap X))).hom.HomotopicRel
          (BasedMap.id Z).hom {Z.point} := by
      subst Z
      exact pinch_left X
    exact transport Y.toBasedSpace h
  p₂c := by
    have transport (Z : BasedSpace.{u}) (hz : Z = suspension X) :
        ((wedgePr₂ Z).comp
          (cast (congrArg (fun S => BasedMap S (wedgeModel S)) hz.symm) (pinchMap X))).hom.HomotopicRel
          (BasedMap.id Z).hom {Z.point} := by
      subst Z
      exact pinch_right X
    exact transport Y.toBasedSpace h
  glueHomotopies := glueWedgeHomotopies

theorem preservesAdd : Specs.Expected.preservesAdd.{u} := by
  intro D e he P X Y h n
  exact (suspensionPinch X.toBasedSpace Y h).comparison_additive D e he P Y n

end JointGeometry.EM.SuspensionPinch
