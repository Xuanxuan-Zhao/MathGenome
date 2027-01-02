import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SubdivisionPrisms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Admissible
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.Subdivision
open Set Structures P202.Cellular P202Specs.Topology
open scoped unitInterval
open Classical
open private perturb from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools

namespace Prisms

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] (P : Tri X) (Q : Tri Y) (e : Y ≃ₜ X × I)

def Compatible : Prop :=
  ∀ s ∈ Q.K.faces, ∃ t ∈ P.K.faces, ∃ a : (Q.V → ℝ) →ᵃ[ℝ] ((P.V → ℝ) × ℝ),
    ∀ y : Y, (Q.h.symm y).val ∈ faceSet s →
      (P.h.symm (e y).1).val ∈ faceSet t ∧
      a (Q.h.symm y).val = ((P.h.symm (e y).1).val,(e y).2.val)

def block (s : Finset P.V) : Set Y :=
  {y | (P.h.symm (e y).1).val ∈ faceSet s}

theorem closedBlock (s : Finset P.V) : IsClosed (block P e s) := by
  have cl : IsClosed (faceSet s) := by
    unfold faceSet
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  exact cl.preimage (show Continuous (fun y => (P.h.symm (e y).1).val) by fun_prop)

private theorem faceOfSupport {V : Type} {x : V → ℝ} {s t : Finset V}
    (hx : x ∈ faceSet s) (hz : ∀ i, i ∉ t → x i = 0) : x ∈ faceSet t := by
  refine ⟨hx.1,hz,?_⟩
  rw [Finset.sum_subset (show t ⊆ s ∪ t from Finset.subset_union_right)
    (fun i _ hi => hz i hi), ← Finset.sum_subset (show s ⊆ s ∪ t from Finset.subset_union_left)
    (fun i _ hi => hx.2.1 i hi),hx.2.2]

/-- The minimal face of the base is constant on an open cell. -/
theorem blockCells (h : Compatible P Q e) (t : Finset P.V) (n) (c : Cell Y n) :
    (openCell Y n c ∩ block P e t).Nonempty → openCell Y n c ⊆ block P e t := by
  rw [Q.interiors]
  rintro ⟨x,⟨hx,pos⟩,ht⟩ y ⟨hy,_⟩
  let s := (Q.cells n c).val
  have hs : s ∈ Q.K.faces := (Q.cells n c).property.1
  obtain ⟨u,_,a,ha⟩ := h s hs
  apply faceOfSupport (ha y hy).1
  intro i hi
  let w := (Q.h.symm y).val - (Q.h.symm x).val
  obtain ⟨r,hr,_,hm⟩ := perturb hx pos w
    (fun j hj => by simp [w,hx.2.1 j hj,hy.2.1 j hj])
    (by simp only [w,Pi.sub_apply,Finset.sum_sub_distrib,hx.2.2,hy.2.2,sub_self])
  let z : ↥(realization Q.K) := ⟨_,mem_iUnion₂.mpr ⟨s,hs,hm⟩⟩
  obtain ⟨hz,he⟩ := ha (Q.h z) (by rw [Q.h.symm_apply_apply]; exact hm)
  rw [Q.h.symm_apply_apply] at he
  have eq : a z.val = (-r) • (a (Q.h.symm y).val - a (Q.h.symm x).val) +
      a (Q.h.symm x).val := by
    change a ((-r) • w + (Q.h.symm x).val) = _
    rw [show a ((-r) • w + (Q.h.symm x).val) =
      a.linear ((-r) • w) + a (Q.h.symm x).val from a.map_vadd _ _,map_smul]
    rw [show a.linear w = a (Q.h.symm y).val - a (Q.h.symm x).val from
      a.linear_apply_vsub _ _]
  rw [he,(ha y hy).2,(ha x hx).2] at eq
  have E := congrArg (fun p : (P.V → ℝ) × ℝ => p.1 i) eq
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul,ht.2.1 i hi,sub_zero,add_zero] at E
  nlinarith [hz.1 i,(ha y hy).1.1 i]

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointTopology.CellChains P202Specs.RelativeSingularChains P202Specs.SingularChains
open KTheoryFoundations.RelativeObstructionStages

set_option backward.isDefEq.respectTransparency false in
theorem exactOfContraction (A : Subcomplex Y) (H : C(I × Y,Y))
    (start : ∀ y, H (0,y) ∈ A.carrier) (stop : ∀ y, H (1,y) = y)
    (stable : ∀ t y, y ∈ A.carrier → H (t,y) ∈ A.carrier) (n : ℕ) :
    (complex A ℤ ℤ).ExactAt n := by
  obtain ⟨iso,_⟩ := JointTopology.CellChains.comparison.{0,0,0} ℤ ℤ
  rw [exactAt_iff_isZero_homology]
  apply IsZero.of_iso _ (iso A n)
  let T := total A
  let f : T ⟶ T := ⟨TopCat.ofHom ⟨fun y => H (0,y),by fun_prop⟩,fun y _ => start y⟩
  let F : P202Specs.PrismHomotopy.PairHomotopy f (𝟙 T) :=
    ⟨⟨H,fun _ => rfl,stop⟩,fun t y => stable t y.val y.property⟩
  let g : T.space ⟶ T.sub := TopCat.ofHom
    ⟨fun y => ⟨f.map y,start y⟩,f.map.hom.continuous.subtype_mk _⟩
  have z : relativeMap (ordinaryFunctor ℤ ℤ) f = 0 := by
    apply (cancel_epi (projection (ordinaryFunctor ℤ ℤ) T)).mp
    rw [projection_map,show f.map = g ≫ T.inclusion from rfl,Functor.map_comp,
      Category.assoc,cokernel.condition]
    simp
  have eq := (P202.PrismHomotopy.relativeHomology ℤ ℤ F n).1
  rw [CategoryTheory.Functor.map_id] at eq
  apply (IsZero.iff_id_eq_zero _).mpr
  refine eq.symm.trans ?_
  change homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) f) (n : ℤ) = 0
  rw [z]
  simp

def lowerHeight (t : I) (y : Y) : Y := e.symm ((e y).1,t * (e y).2)

theorem blockStable (s : Finset P.V) (t : I) (y : Y) :
    lowerHeight e t y ∈ block P e s ↔ y ∈ block P e s := by
  simp [block,lowerHeight]

/-- Integral acyclicity of a prism modulo the bottom and any union
of sides, with the actual restricted characteristic disks. -/
theorem blockExact (s : Finset P.V) (D : Set Y)
    (hd : ∀ t y, y ∈ D → lowerHeight e t y ∈ D)
    (B : Subcomplex Y) (hb : B.carrier = block P e s) :
    letI := subcomplexCWStructure B
    ∀ A : Subcomplex B, A.carrier = {y : B | (e y.val).2 = 0 ∨ y.val ∈ D} →
    ∀ n, (complex A ℤ ℤ).ExactAt n := by
  letI := subcomplexCWStructure B
  intro A ha
  have keep (t : I) (y : B) : lowerHeight e t y.val ∈ B.carrier := by
    exact hb.symm.subset ((blockStable P e s t y.val).mpr (hb.subset y.property))
  let H : C(I × B,B) :=
    ⟨fun p => ⟨lowerHeight e p.1 p.2.val,keep _ _⟩,by unfold lowerHeight; fun_prop⟩
  apply exactOfContraction A H
  · intro y
    rw [ha]
    left
    change (e (lowerHeight e 0 y.val)).2 = 0
    simp [lowerHeight]
  · intro y
    apply Subtype.ext
    change lowerHeight e 1 y.val = y.val
    simp [lowerHeight]
  · intro t y hy
    rw [ha] at hy ⊢
    rcases hy with hy|hy
    · left
      change (e (lowerHeight e t y.val)).2 = 0
      simp [lowerHeight,hy]
    · exact Or.inr (hd t _ hy)

def prisms (S : Finset (Finset P.V)) : Set Y := ⋃ s ∈ S, block P e s

theorem prismsStable (S : Finset (Finset P.V)) (t : I) (y : Y) (hy : y ∈ prisms P e S) :
    lowerHeight e t y ∈ prisms P e S := by
  obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp hy
  exact mem_iUnion₂.mpr ⟨s,hs,(blockStable P e s t y).mpr h⟩

theorem prismsFull : prisms P e P.finite.toFinset = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨s,hs,hy⟩ := mem_iUnion₂.mp (P.h.symm (e y).1).property
  exact mem_iUnion₂.mpr ⟨s,P.finite.mem_toFinset.mpr hs,hy⟩

theorem prismsClosed (S : Finset (Finset P.V)) : IsClosed (prisms P e S) :=
  isClosed_biUnion_finset fun s _ => closedBlock P e s

theorem prismsCells (h : Compatible P Q e) (S : Finset (Finset P.V)) (n) (c : Cell Y n) :
    (openCell Y n c ∩ prisms P e S).Nonempty → openCell Y n c ⊆ prisms P e S := by
  rintro ⟨x,hx,hD⟩ y hy
  obtain ⟨s,hs,hx'⟩ := mem_iUnion₂.mp hD
  exact mem_iUnion₂.mpr ⟨s,hs,blockCells P Q e h s n c ⟨x,hx,hx'⟩ hy⟩

theorem restrictCells (A B : Subcomplex Y) :
    letI := subcomplexCWStructure B
    ∃ D : Subcomplex B, D.carrier = Subtype.val ⁻¹' A.carrier := by
  letI := subcomplexCWStructure B
  apply carrierOfCells _ ((P202.Topology.subcomplexClosed A).preimage continuous_subtype_val)
  intro n c
  change B.cells n at c
  rintro ⟨x,⟨z,rfl⟩,hx⟩ y ⟨w,rfl⟩
  exact (DeckChains.cell_mem A c.val w).mp ((DeckChains.cell_mem A c.val z).mpr hx)

theorem stageExists (h : Compatible P Q e) (A : Subcomplex Y) (S : Finset (Finset P.V)) :
    ∃ C : Subcomplex Y, C.carrier = A.carrier ∪ prisms P e S := by
  apply carrierOfCells _ ((P202.Topology.subcomplexClosed A).union (prismsClosed P e S))
  rintro n c ⟨x,hx,hA|hS⟩
  · obtain ⟨z,rfl⟩ := hx
    rintro _ ⟨w,rfl⟩
    exact Or.inl ((DeckChains.cell_mem A c w).mp ((DeckChains.cell_mem A c z).mpr hA))
  · exact fun _ hy => Or.inr (prismsCells P Q e h S n c ⟨x,hx,hS⟩ hy)

theorem stepExact (h : Compatible P Q e) (A : Subcomplex Y)
    (ha : A.carrier = {y | (e y).2 = 0}) (S : Finset (Finset P.V)) (s : Finset P.V)
    (C : Subcomplex Y) (hc : C.carrier = A.carrier ∪ prisms P e S) :
    ∃ B : Subcomplex Y, B.carrier = block P e s ∧
      letI := subcomplexCWStructure B
      ∃ D : Subcomplex B, D.carrier = Subtype.val ⁻¹' C.carrier ∧
        ∀ n, (complex D ℤ ℤ).ExactAt n := by
  obtain ⟨B,hb⟩ := carrierOfCells _ (closedBlock P e s) (blockCells P Q e h s)
  letI := subcomplexCWStructure B
  obtain ⟨D,hd⟩ := restrictCells C B
  refine ⟨B,hb,D,hd,blockExact P e s _ (prismsStable P e S) B hb D ?_⟩
  rw [hd,hc,ha]
  rfl

/- Choose one sheet on a closed prism, including all of its faces.
The empty prism needs no choice of point. -/
set_option maxHeartbeats 800000 in
theorem blockLift (s : Finset P.V) (hs : s ∈ P.K.faces)
    (B : Subcomplex Y) (hb : B.carrier = block P e s)
    {E : Type} [TopologicalSpace E] (q : E → Y) (hq : P202Specs.Topology.Covering q) :
    ∃ l : C(B,E), ∀ x, q (l x) = x.val := by
  cases isEmpty_or_nonempty B with
  | inl h =>
    exact ⟨⟨isEmptyElim,continuous_of_discreteTopology⟩,fun x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨a⟩ := h
    let u (x : B) := (P.h.symm (e x.val).1).val
    have hu (x : B) : u x ∈ faceSet s := hb.subset x.property
    let v (p : I × B) := (1 - p.1.val) • u a + p.1.val • u p.2
    have hv (p : I × B) : v p ∈ realization P.K :=
      mem_iUnion₂.mpr ⟨s,hs,Admissibility.convex_face s (hu a) (hu p.2)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)⟩
    let w : I × B → ↥(realization P.K) := fun p => ⟨v p,hv p⟩
    have cw : Continuous w := by unfold w v u; fun_prop
    let L : C(I × B,Y) := ⟨fun p => e.symm (P.h (w p),p.1 * (e p.2.val).2),by fun_prop⟩
    obtain ⟨z',hz'⟩ := hq.1 (e.symm ((e a.val).1,0))
    let c : C(B,E) := ContinuousMap.const _ z'
    have h0 (x : B) : L (0,x) = q (c x) := by
      have hw : w (0,x) = P.h.symm (e a.val).1 := Subtype.ext (by simp [w,v,u])
      change e.symm (P.h (w (0,x)),(0 : I) * (e x.val).2) = q z'
      rw [hw,P.h.apply_symm_apply,zero_mul,hz']
    have cov := P202.Topology.covering_to_library hq
    let T := cov.liftHomotopy L c h0
    refine ⟨⟨fun x => T (1,x),by fun_prop⟩,fun x => ?_⟩
    refine (congrFun (cov.liftHomotopy_lifts L c h0) (1,x)).trans ?_
    have hw : w (1,x) = P.h.symm (e x.val).1 := Subtype.ext (by simp [w,v,u])
    change e.symm (P.h (w (1,x)),(1 : I) * (e x.val).2) = x.val
    rw [hw,P.h.apply_symm_apply,one_mul,Prod.mk.eta,e.symm_apply_apply]

variable {E : Type} [TopologicalSpace E]

/-- A filtration by attaching subcomplexes with sections of the cover.
At each step the relative group is computed on the attached subcomplex
modulo its intersection with the previous stage. -/
inductive FilteredPair (q : E → Y) (A : Subcomplex Y) : Set Y → Prop where
  | bottom : FilteredPair q A A.carrier
  | attach (C B : Subcomplex Y) (prev : FilteredPair q A C.carrier)
      (l : C(B,E)) (hl : ∀ x, q (l x) = x.val)
      (ac : letI := subcomplexCWStructure B
            ∃ D : Subcomplex B, D.carrier = Subtype.val ⁻¹' C.carrier ∧
              ∀ n, (complex D ℤ ℤ).ExactAt n) :
      FilteredPair q A (C.carrier ∪ B.carrier)

theorem filtered (h : Compatible P Q e) (A : Subcomplex Y)
    (ha : A.carrier = {y | (e y).2 = 0}) (q : E → Y) (hq : P202Specs.Topology.Covering q) :
    FilteredPair q A univ := by
  suffices ∀ S : Finset (Finset P.V), ↑S ⊆ P.K.faces →
      FilteredPair q A (A.carrier ∪ prisms P e S) by
    simpa only [prismsFull,union_univ] using this P.finite.toFinset (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simpa [prisms] using (FilteredPair.bottom (q := q) (A := A))
  | @insert s S _ ih =>
    intro hS
    obtain ⟨C,hc⟩ := stageExists P Q e h A S
    obtain ⟨B,hb,ac⟩ := stepExact P Q e h A ha S s C hc
    obtain ⟨l,hl⟩ := blockLift P e s (hS (Finset.mem_insert_self _ _)) B hb q hq
    have prev : FilteredPair q A C.carrier := hc.symm ▸
      ih (fun _ hx => hS (Finset.mem_insert_of_mem hx))
    have eq : A.carrier ∪ prisms P e (insert s S) = C.carrier ∪ B.carrier := by
      rw [hc,hb]
      simp [prisms,union_comm,union_left_comm]
    rw [eq]
    exact .attach C B prev l hl ac

open DeckSpec JointTopology.Homotopy SimpleSpec

/-- Reduction to the chain-level assembly for filtered pairs. -/
theorem prismOfAssembly
    (assemble : ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Y]
      [Finite (Σ n, Cell Y n)] (A : Subcomplex Y) (p : C(Y,Z)) (b : Z),
      P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))) →
      FilteredPair (DeckSpec.projection p b) A univ →
      ∃ K : BasedComplex (Pi1 Z b), Presents A p b K ∧ IntegralFiltration K) :
    prismSpec := by
  intro X Y _ _ _ _ P Q e A ha h Z _ p b hp
  letI := Q.finiteCells
  obtain ⟨K,hK,fil⟩ := assemble A p b hp
    (filtered P Q e h A ha _ (Covering.pullCovering p hp))
  exact relativeZero hK fil


open JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

section SectionMap
variable {Z : Type} [TopologicalSpace Z] {p : C(Y,Z)} {b : Z}
    {A : Subcomplex Y} {ω : ∀ n, DiskOrientation.{0} n} {k : Choices p b A}
    [CWStructure (DeckSpec.Space p b)] (F : Frame p b A ω k)
    (B : Subcomplex Y) (l : C(B,DeckSpec.Space p b)) (hl : ∀ x, (l x).val.1 = x.val)

local instance restricted : CWStructure B.carrier := subcomplexCWStructure B
def sectionCell : CellularMap B (DeckSpec.Space p b) := by
  exact ⟨l,by
    intro d x hx
    apply (skeletal F d _).mpr
    rw [hl]
    obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp hx
    obtain ⟨c,w,hw⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨n,hn,mem_iUnion.mpr
      ⟨(show B.cells n from c).val,w,congrArg Subtype.val hw⟩⟩⟩


variable (D : Subcomplex B) (hd : D.carrier = Subtype.val ⁻¹' A.carrier)

include hl hd in
theorem sectionStable : MapsTo (sectionCell F B l hl).map D.carrier F.B.carrier := by
  intro x hx
  rw [F.carrier]
  change (l x).val.1 ∈ A.carrier
  rw [hl]
  exact hd.subset hx

def sectionRows (n : ℕ) : group D ℤ ℤ n →+ Rows b A n :=
  (F.coord n).toAddMonoidHom.comp
    (layerPush D F.B (sectionCell F B l hl) (sectionStable F B l hl D hd) n).hom.toAddMonoidHom

theorem sectionBoundary (n : ℕ) (x : group D ℤ ℤ (n+1)) :
    F.diff n (sectionRows F B l hl D hd (n+1) x) =
      sectionRows F B l hl D hd n (boundary D ℤ ℤ n x) := by
  let f := sectionCell F B l hl
  let h := sectionStable F B l hl D hd
  change F.diff n (F.coord _ (layerPush D F.B f h _ x)) = F.coord _ _
  refine (F.boundary_eq n (layerPush D F.B f h (n+1) x)).trans ?_
  exact congrArg (F.coord n) (DeckChains.Sweep.top_boundary (chainMapOf D F.B ℤ ℤ f h) n x)

def ambient (n : ℕ) (i : RelCell D n) : RelCell A n :=
  ⟨(show B.cells n from i.val).val,by
    intro ha
    let z : OpenDisk n := ⟨0,by simp⟩
    apply i.property
    apply (DeckChains.cell_mem D i.val z).mpr
    exact hd.symm.subset ((DeckChains.cell_mem A _ z).mp ha)⟩

theorem sectionGenerator
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (n : ℕ) (i : RelCell D n) :
    ∃ g : Pi1 Z b, sectionRows F B l hl D hd n (diskClass D n i (ω n)) =
      Finsupp.single (ambient B D hd n i) (MonoidAlgebra.single g 1) := by
  let j := ambient B D hd n i
  let a : Lift p b j.val :=
    ⟨l.comp (characteristic B n i.val),fun z => hl (characteristic B n i.val z)⟩
  obtain ⟨g,hg⟩ := (DeckChains.translate_bijective hp (k n j)).surjective a
  let u := F.idx n ⟨j,a⟩
  let v := F.idx n ⟨j,k n j⟩
  have eu : layerPush D F.B (sectionCell F B l hl) (sectionStable F B l hl D hd) n
      (diskClass D n i (ω n)) = diskClass F.B n u (ω n) := by
    apply DeckChains.push_disk
    intro z
    unfold u
    rw [F.chart]
    rfl
  have ev : leftC F.action g n (diskClass F.B n v (ω n)) = diskClass F.B n u (ω n) := by
    apply DeckChains.push_disk
    intro z
    unfold v u
    rw [F.chart,F.chart,F.acts]
    exact congrArg (fun t : Lift p b j.val => t.val z) hg
  have eg : F.coord n (diskClass F.B n v (ω n)) = Finsupp.single j 1 := F.gen n j
  refine ⟨g,?_⟩
  change F.coord n (layerPush D F.B _ _ n _) = _
  rw [eu,← ev,F.equivariant,eg,Finsupp.smul_single,smul_eq_mul,mul_one]

end SectionMap
section Assembly
open SimpleMaps BasedComplex
open scoped MonoidAlgebra
open private stdStack from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
variable {G : Type} [Group G] {U V : BasedComplex G}

/-- Exactness of the union follows by first filling in the quotient and
then filling the corrected cycle in the previous stage. -/
theorem glue (T : Chains G) (u : IntegralFiltration U) (v : IntegralFiltration V)
    (e : ∀ i, (U.V i × V.V i) ≃ₗ[ℤ[G]] T.V i)
    (incl : ∀ i x, T.d i (e (i+1) (x,0)) = e i (U.d i x,0))
    (quot : ∀ i z, ((e i).symm (T.d i z)).2 = V.d i ((e (i+1)).symm z).2)
    (base : ∀ i, ∃ perm : (Fin (U.r i) ⊕ Fin (V.r i)) ≃ Fin (T.r i),
      (∀ j, e i (Pi.single j 1,0) = Pi.single (perm (.inl j)) 1) ∧
      (∀ j, e i (0,Pi.single j 1) = Pi.single (perm (.inr j)) 1)) :
    ∃ h : ∀ i, LinearMap.ker (T.d i) = LinearMap.range (T.d (i+1)),
      IntegralFiltration (BasedComplex.ofBounded T.r T.bounded T.d h) := by
  have exactT (i) : LinearMap.ker (T.d i) = LinearMap.range (T.d (i+1)) := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    refine ⟨fun hz => ?_,by rintro ⟨x,rfl⟩; exact T.dd i x⟩
    have hy : ((e (i+1)).symm z).2 ∈ LinearMap.range (V.d (i+1)) := by
      rw [← V.exactAt,LinearMap.mem_ker,← quot,hz,map_zero]
      rfl
    obtain ⟨y,hy⟩ := hy
    let w := e (i+1+1) (0,y)
    have hq : ((e (i+1)).symm (z - T.d (i+1) w)).2 = 0 := by
      rw [map_sub,Prod.snd_sub,quot]
      simp [w,hy]
    let x := ((e (i+1)).symm (z - T.d (i+1) w)).1
    have hx : e (i+1) (x,0) = z - T.d (i+1) w := by
      apply (e (i+1)).symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact Prod.ext rfl hq.symm
    have hu : x ∈ LinearMap.range (U.d (i+1)) := by
      rw [← U.exactAt,LinearMap.mem_ker]
      have a := incl i x
      rw [hx,map_sub,hz,T.dd,sub_zero] at a
      exact congrArg Prod.fst ((e i).injective (a.symm.trans (map_zero _).symm))
    obtain ⟨a,ha⟩ := hu
    exact ⟨e (i+1+1) (a,0) + w,by rw [map_add,incl,ha,hx,sub_add_cancel]⟩
  let K := BasedComplex.ofBounded T.r T.bounded T.d exactT
  let extn : Extension U K V := {
    incl := fun i => (e i).toLinearMap.comp (LinearMap.inl _ _ _)
    sec := fun i => (e i).toLinearMap.comp (LinearMap.inr _ _ _)
    quot := fun i => (LinearMap.snd _ _ _).comp (e i).symm.toLinearMap
    ret := fun i => (LinearMap.fst _ _ _).comp (e i).symm.toLinearMap
    ci := incl
    cq := fun i z => (quot i z).symm
    ri := fun i x => congrArg Prod.fst ((e i).symm_apply_apply (x,0))
    qi := fun i x => congrArg Prod.snd ((e i).symm_apply_apply (x,0))
    qs := fun i x => congrArg Prod.snd ((e i).symm_apply_apply (0,x))
    rs := fun i x => congrArg Prod.fst ((e i).symm_apply_apply (0,x))
    decomp := by
      intro i z
      change e i (((e i).symm z).1,0) + e i (0,((e i).symm z).2) = z
      rw [← map_add]
      simp; exact (e i).apply_symm_apply z }
  refine ⟨exactT,.extension extn ?_ u v⟩
  exact stdStack extn.incl extn.sec base

end Assembly


section Integral
open scoped MonoidAlgebra

theorem fill (D : Subcomplex Y) (ac : ∀ n, (complex D ℤ ℤ).ExactAt n)
    (n : ℕ) (x : group D ℤ ℤ n)
    (hx : ∀ m (h : n = m+1), boundary D ℤ ℤ m (h ▸ x) = 0) :
    ∃ y, boundary D ℤ ℤ n y = x := by
  let K := complex D ℤ ℤ
  let c := ComplexShape.down ℕ
  have h : (K.sc' (n+1) n (c.next n)).Exact :=
    (K.exactAt_iff' _ _ _ (by simp) rfl).mp (ac n)
  have hg : K.d n (c.next n) x = 0 := by
    cases n with
    | zero =>
      rw [K.shape _ _ (by simp)]
      rfl
    | succ m =>
      rw [c.next_eq' (show c.Rel (m+1) m by simp [c])]
      simp only [K,JointTopology.CellChains.complex,ChainComplex.of_d]; exact hx m rfl
  obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp h x hg
  change K.d (n+1) n y = x at hy
  exact ⟨y,by simp only [K,JointTopology.CellChains.complex,ChainComplex.of_d] at hy; exact hy⟩

attribute [-instance] MonoidAlgebra.instSMulForallOfIsLeftCancelSMulOfSMulWithZero in
def integralLinear {m n : ℕ} (f : (Fin m → ℤ[Unit]) →+ (Fin n → ℤ[Unit])) :
    (Fin m → ℤ[Unit]) →ₗ[ℤ[Unit]] (Fin n → ℤ[Unit]) where
  toFun := f
  map_add' := map_add f
  map_smul' r x := by
    let a : ℤ[Unit] ≃+* ℤ := MonoidAlgebra.uniqueRingEquiv Unit
    have hr : r = (a r) • (1 : ℤ[Unit]) := by
      apply a.injective
      rw [map_zsmul,map_one,zsmul_eq_mul,Int.cast_id,mul_one]
    conv_lhs => rw [hr,smul_assoc,one_smul,map_zsmul]
    change _ = r • f x
    conv_rhs => rw [hr,smul_assoc,one_smul]


theorem integralBlock (D : Subcomplex Y) (ac : ∀ n, (complex D ℤ ℤ).ExactAt n)
    (r : ℤ → ℕ) (neg : ∀ i, i < 0 → r i = 0)
    (a : ∀ n : ℕ, (Fin (r n) → ℤ[Unit]) ≃+ group D ℤ ℤ n) :
    ∃ d : ∀ i, (Fin (r (i+1)) → ℤ[Unit]) →ₗ[ℤ[Unit]] (Fin (r i) → ℤ[Unit]),
      (∀ i, LinearMap.ker (d i) = LinearMap.range (d (i+1))) ∧
      ∀ (n : ℕ) (x : Fin (r (n+1)) → ℤ[Unit]),
        a n (d n x) = boundary D ℤ ℤ n (a (n+1) x) := by
  let d : ∀ i, (Fin (r (i+1)) → ℤ[Unit]) →ₗ[ℤ[Unit]] (Fin (r i) → ℤ[Unit])
    | .ofNat n => integralLinear ((a n).symm.toAddMonoidHom.comp
      ((boundary D ℤ ℤ n).hom.toAddMonoidHom.comp (a (n+1)).toAddMonoidHom))
    | .negSucc _ => 0
  have bd (n : ℕ) (x : Fin (r (n+1)) → ℤ[Unit]) :
      a n (d n x) = boundary D ℤ ℤ n (a (n+1) x) :=
    (a n).apply_symm_apply _
  have lift (n : ℕ) (x : Fin (r n) → ℤ[Unit])
      (hx : ∀ m (h : n = m+1), boundary D ℤ ℤ m (h ▸ a n x) = 0) :
      ∃ y, d n y = x := by
    obtain ⟨y,hy⟩ := fill D ac n (a n x) hx
    refine ⟨(a (n+1)).symm y,(a n).injective ?_⟩
    rw [bd,AddEquiv.apply_symm_apply,hy]
  have hd (i) : LinearMap.ker (d i) = LinearMap.range (d (i+1)) := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    constructor
    · intro hx
      match i with
      | .ofNat n =>
        apply lift (n+1) x
        intro m hm
        obtain rfl := Nat.succ.inj hm
        change boundary D ℤ ℤ n (a (n+1) x) = 0
        rw [← bd,hx,map_zero]
      | .negSucc 0 =>
        exact lift 0 x (by intro m h; omega)
      | .negSucc (n+1) =>
        refine ⟨0,?_⟩
        funext j
        have hh : Fin (r (Int.negSucc (n+1)+1)) → False := by
          rw [neg _ (by omega)]
          exact Fin.elim0
        exact (hh j).elim
    · rintro ⟨y,rfl⟩
      match i with
      | .ofNat n =>
        apply (a n).injective
        rw [map_zero]
        erw [bd n,bd (n+1)]
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (square D ℤ ℤ n)) (a (n+2) y)
      | .negSucc _ => rfl
  exact ⟨d,hd,bd⟩


theorem orientedEquiv (D : Subcomplex Y) (n m : ℕ)
    (j : Fin m ≃ RelCell D n) (ω : DiskOrientation.{0} n) :
    ∃ a : (Fin m → ℤ[Unit]) ≃+ group D ℤ ℤ n,
      ∀ i, a (Pi.single i 1) = diskClass D n (j i) ω := by
  obtain ⟨d,hd⟩ := DeckChains.diskBasis D n ω
  letI : Finite (RelCell D n) := Finite.of_equiv _ j
  let e := (d.repr.trans (Finsupp.linearEquivFunOnFinite _ _ _)).trans
    (LinearEquiv.funCongrLeft _ _ j)
  let a : (Fin m → ℤ[Unit]) ≃+ (Fin m → ℤ) :=
    AddEquiv.piCongrRight fun _ => (MonoidAlgebra.uniqueRingEquiv Unit).toAddEquiv
  refine ⟨a.trans e.symm.toAddEquiv,fun i => ?_⟩
  rw [← hd]
  apply e.injective
  change e (e.symm (a (Pi.single i 1))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext k
  change MonoidAlgebra.uniqueRingEquiv Unit ((Pi.single i 1 : Fin m → ℤ[Unit]) k) =
    d.repr (d (j i)) (j k)
  simp [Pi.single_apply,Finsupp.single_apply,eq_comm,apply_ite (MonoidAlgebra.uniqueRingEquiv Unit)] 
  rw [show (1 : ℤ[Unit]).coeff PUnit.unit = 1 from MonoidAlgebra.coeff_one_one]

structure IntegralModel (D : Subcomplex Y) (ω : ∀ n, DiskOrientation.{0} n) where
  K : BasedComplex Unit
  neg : ∀ i, i < 0 → K.r i = 0
  idx : ∀ n : ℕ, Fin (K.r n) ≃ RelCell D n
  a : ∀ n : ℕ, K.V n ≃+ group D ℤ ℤ n
  gen : ∀ (n : ℕ) i, a n (Pi.single i 1) = diskClass D n (idx n i) (ω n)
  bd : ∀ (n : ℕ) x, a n (K.d n x) = boundary D ℤ ℤ n (a (n+1) x)

theorem model [Finite (Σ n, Cell Y n)] (D : Subcomplex Y)
    (ω : ∀ n, DiskOrientation.{0} n) (ac : ∀ n, (complex D ℤ ℤ).ExactAt n) :
    Nonempty (IntegralModel D ω) := by
  letI fin (n : ℕ) : Fintype (RelCell D n) := by
    letI : Finite (Cell Y n) := Finite.of_injective (Sigma.mk n : Cell Y n → Σ m, Cell Y m)
      (by intro x y h; exact eq_of_heq (Sigma.mk.inj h).2)
    exact Fintype.ofFinite _
  let r (i : ℤ) := if i < 0 then 0 else Fintype.card (RelCell D i.toNat)
  have neg : ∀ i, i < 0 → r i = 0 := fun i hi => ite_eq_left hi
  obtain ⟨m,hm⟩ := (Set.finite_range (fun z : Σ n, Cell Y n => z.1)).bddAbove
  have hb : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0 := by
    refine ⟨0,m,fun i hi => ?_⟩
    unfold r
    split
    · rfl
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun c => ?_⟩
    have : i.toNat ≤ m := hm (mem_range_self (f := fun z : Σ n, Cell Y n => z.1) ⟨_,c.val⟩)
    omega
  let idx : ∀ n : ℕ, Fin (r n) ≃ RelCell D n := fun n =>
    (finCongr (by simp [r])).trans (Fintype.equivFin _).symm
  choose a gen using fun n => orientedEquiv D n _ (idx n) (ω n)
  obtain ⟨d,he,bd⟩ := integralBlock D ac r neg a
  exact ⟨⟨BasedComplex.ofBounded r hb d he,neg,idx,a,gen,bd⟩⟩

end Integral

/- Passing a split contraction through the coefficient map avoids any flatness hypothesis. -/
section ScalarExtension
open BasedComplex
open scoped MonoidAlgebra
open private project_succ on_boundary from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_3

variable {G H : Type} [Group G] [Group H] (φ : H →* G)

def extendMap {m n : ℕ} (f : (Fin m → ℤ[H]) →ₗ[ℤ[H]] (Fin n → ℤ[H])) :
    (Fin m → ℤ[G]) →ₗ[ℤ[G]] (Fin n → ℤ[G]) :=
  (f.toMatrixRight'.map (MonoidAlgebra.mapDomainRingHom ℤ φ)).toLinearMapRight'

theorem extendEntry {m n : ℕ} (f : (Fin m → ℤ[H]) →ₗ[ℤ[H]] (Fin n → ℤ[H])) (i j) :
    extendMap φ f (Pi.single i 1) j =
      MonoidAlgebra.mapDomainRingHom ℤ φ (f (Pi.single i 1) j) := by
  exact congrArg (fun M : Matrix (Fin m) (Fin n) ℤ[G] => M i j)
    (LinearMap.toMatrixRight'.apply_symm_apply (f.toMatrixRight'.map
      (MonoidAlgebra.mapDomainRingHom ℤ φ)))

theorem extendComp {m n k : ℕ} (f : (Fin m → ℤ[H]) →ₗ[ℤ[H]] (Fin n → ℤ[H]))
    (g : (Fin n → ℤ[H]) →ₗ[ℤ[H]] (Fin k → ℤ[H])) :
    extendMap φ (g.comp f) = (extendMap φ g).comp (extendMap φ f) := by
  simp [extendMap]

theorem extendExact (K : BasedComplex H) (i : ℤ) :
    LinearMap.ker (extendMap φ (K.d i)) = LinearMap.range (extendMap φ (K.d (i+1))) := by
  obtain ⟨L⟩ := hasSplit K
  let s := fun j => (L.lift j).comp (L.project j)
  have hom : (K.d (i+1)).comp (s (i+1)) + (s i).comp (K.d i) = LinearMap.id := by
    apply LinearMap.ext
    intro z
    change K.d (i+1) (L.lift (i+1) (L.project (i+1) z)) +
      L.lift i (L.project i (K.bd i z).val) = z
    rw [L.right,project_succ,on_boundary,sub_add_cancel]
  have add {m n : ℕ} (f g : (Fin m → ℤ[H]) →ₗ[ℤ[H]] (Fin n → ℤ[H])) :
      extendMap φ (f+g) = extendMap φ f + extendMap φ g := by
    unfold extendMap
    rw [← map_add, map_add LinearMap.toMatrixRight']
    congr 1
    exact Matrix.ext fun i j => map_add (MonoidAlgebra.mapDomainRingHom ℤ φ) (f.toMatrixRight' i j) (g.toMatrixRight' i j)
  have he := congrArg (extendMap φ) hom
  rw [add,extendComp,extendComp] at he
  have one : extendMap φ (LinearMap.id : K.V (i+1) →ₗ[ℤ[H]] K.V (i+1)) = LinearMap.id := by
    simp [extendMap]
  rw [one] at he
  have dd : (K.d i).comp (K.d (i+1)) = 0 := by
    apply LinearMap.ext
    intro z
    change K.d i (K.d (i+1) z) = 0
    apply LinearMap.mem_ker.mp
    rw [K.exactAt]
    exact ⟨z,rfl⟩
  ext z
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hz
    refine ⟨extendMap φ (s (i+1)) z,?_⟩
    have eq := DFunLike.congr_fun he z
    simpa only [LinearMap.add_apply,LinearMap.comp_apply,hz,map_zero,add_zero,
      LinearMap.id_apply] using eq
  · rintro ⟨y,rfl⟩
    rw [← LinearMap.comp_apply,← extendComp,dd]
    simp [extendMap]

def extended (K : BasedComplex H) : BasedComplex G :=
  ofBounded K.r K.bounded (fun i => extendMap φ (K.d i)) (extendExact φ K)

theorem extendedIntegral [Subsingleton H] (K : BasedComplex H) :
    IntegralFiltration (extended φ K) := by
  refine .integral K φ ⟨fun _ => Equiv.refl _,fun _ _ => (1,1),?_⟩
  intro i j k
  have hu : SimpleMaps.Transport.unit ((1,1) : SimpleMaps.Transport.Weight G) = 1 := rfl
  rw [hu,one_mul,mul_one]
  exact extendEntry φ (K.d i) j k

end ScalarExtension


section Layer
open scoped MonoidAlgebra

theorem readIntegral {m : ℕ} {J G : Type} [Group G]
    (j : Fin m → J) (inj : Function.Injective j) (g : Fin m → G)
    (f : (Fin m → ℤ[Unit]) →+ (J →₀ ℤ[G]))
    (gen : ∀ i, f (Pi.single i 1) = Finsupp.single (j i) (MonoidAlgebra.single (g i) 1))
    (x : Fin m → ℤ[Unit]) (i : Fin m) :
    f x (j i) = MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* G) (x i) *
      MonoidAlgebra.single (g i) 1 := by
  let a : ℤ[Unit] ≃+* ℤ := MonoidAlgebra.uniqueRingEquiv Unit
  let ρ := MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* G)
  have scale (r : ℤ[Unit]) : r = a r • (1 : ℤ[Unit]) := by
    apply a.injective
    rw [map_zsmul,map_one,zsmul_eq_mul,Int.cast_id,mul_one]
  have sum : x = ∑ k, a (x k) • (Pi.single k 1 : Fin m → ℤ[Unit]) := by
    funext l
    simp only [Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_eq_single l]
    · rw [Pi.single_eq_same]; exact scale _
    · intro k _ hk
      rw [Pi.single_eq_of_ne (Ne.symm hk),smul_zero]
    · simp
  conv_lhs => rw [sum,map_sum]
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single i]
  · rw [map_zsmul,gen,Finsupp.smul_apply,Finsupp.single_eq_same]
    change _ = ρ (x i) * _
    conv_rhs => rw [scale (x i),map_zsmul,map_one,smul_mul_assoc,one_mul]
  · intro k _ hk
    rw [map_zsmul,gen,Finsupp.smul_apply,Finsupp.single_eq_of_ne (mt (@inj i k) hk.symm),smul_zero]
  · simp

variable {Z : Type} [TopologicalSpace Z] {p : C(Y,Z)} {b : Z}
    {A : Subcomplex Y} {ω : ∀ n, DiskOrientation.{0} n} {k : Choices p b A}
    [CWStructure (DeckSpec.Space p b)] (F : Frame p b A ω k)
    (B : Subcomplex Y) (l : C(B,DeckSpec.Space p b)) (hl : ∀ x, (l x).val.1 = x.val)

local instance restrictedLayer : CWStructure B.carrier := subcomplexCWStructure B

variable (D : Subcomplex B) (hd : D.carrier = Subtype.val ⁻¹' A.carrier)

theorem ambientInj (n : ℕ) : Function.Injective (ambient B D hd n) := by
  intro i j h
  apply Subtype.ext
  have eq : (ambient B D hd n i).val = (ambient B D hd n j).val := congrArg Subtype.val h
  exact Subtype.ext eq

include hl in
set_option maxHeartbeats 800000 in
theorem layerMatrix
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (M : IntegralModel D ω) :
    let j := fun (n : ℕ) i => ambient B D hd n (M.idx n i)
    ∃ g : ∀ n : ℕ, Fin (M.K.r n) → Pi1 Z b,
    ∀ (n : ℕ) i r, MonoidAlgebra.single (g (n+1) i) (1 : ℤ) *
      F.diff n (Finsupp.single (j (n+1) i) 1) (j n r) =
      extendMap (1 : Unit →* Pi1 Z b) (M.K.d n) (Pi.single i 1) r *
        MonoidAlgebra.single (g n r) 1 := by
  intro j
  let f (n : ℕ) := (sectionRows F B l hl D hd n).comp (M.a n).toAddMonoidHom
  have gen (n : ℕ) i : ∃ g : Pi1 Z b, f n (Pi.single i 1) =
      Finsupp.single (j n i) (MonoidAlgebra.single g 1) := by
    change ∃ g : Pi1 Z b, sectionRows F B l hl D hd n (M.a n (Pi.single i 1)) = Finsupp.single (j n i) (MonoidAlgebra.single g 1)
    rw [M.gen]
    exact sectionGenerator F B l hl D hd hp n (M.idx n i)
  choose g hg using gen
  refine ⟨g,fun n i r => ?_⟩
  have inj : Function.Injective (j n) := (ambientInj B D hd n).comp (M.idx n).injective
  have bd : F.diff n (f (n+1) (Pi.single i 1)) = f n (M.K.d n (Pi.single i 1)) := by
    change F.diff n (sectionRows F B l hl D hd (n+1) (M.a (n+1) (Pi.single i 1))) =
      sectionRows F B l hl D hd n (M.a n (M.K.d n (Pi.single i 1)))
    rw [sectionBoundary,M.bd]
  rw [extendEntry,← readIntegral _ inj (g n) (f n) (hg n),← bd,hg]
  let t := MonoidAlgebra.single (g (n+1) i) (1 : ℤ)
  have eq : Finsupp.single (j (n+1) i) t =
      t • (Finsupp.single (j (n+1) i) 1 : Rows b A (n+1)) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [eq,map_smul,Finsupp.smul_apply,smul_eq_mul]

end Layer
/- The quotient of two relative cellular chain groups is computed by deleting
   the cells absorbed by the larger subcomplex, with surviving lifts unchanged. -/
section Projection
open JointTopology.CellQuotients

variable {Z : Type} [TopologicalSpace Z] {p : C(Y,Z)} {b : Z}
    {A C : Subcomplex Y} {ω : ∀ n, DiskOrientation.{0} n} {k : Choices p b A}
    [CWStructure (DeckSpec.Space p b)] (F : Frame p b A ω k)
    (h : A.carrier ⊆ C.carrier)

def survivor {n : ℕ} (i : RelCell C n) : RelCell A n :=
  ⟨i.val,fun hi => i.property (DeckChains.nested_cells A C h n hi)⟩

variable (R : Frame p b C ω (fun _ i => k _ (survivor h i)))

theorem stableProjection : F.B.carrier ⊆ R.B.carrier := by
  rw [F.carrier,R.carrier]
  exact preimage_mono h

def dropRows (n : ℕ) : Rows b A n →+ Rows b C n :=
  (R.coord n).toAddMonoidHom.comp
    ((layerPush F.B R.B (CellularMap.id _) (stableProjection F h R) n).hom.toAddMonoidHom.comp
      (F.coord n).symm.toAddMonoidHom)

theorem dropGenerator (n : ℕ) (i : RelCell A n) :
    dropRows F h R n (Finsupp.single i 1) =
      if hi : i.val ∈ C.cells n then 0 else Finsupp.single (⟨i.val,hi⟩ : RelCell C n) 1 := by
  let a := F.idx n ⟨i,k n i⟩
  let u := diskClass F.B n a (ω n)
  let L := layerPush F.B R.B (CellularMap.id _) (stableProjection F h R) n
  have hu : F.coord n u = Finsupp.single i 1 := F.gen n i
  rw [← hu]
  change R.coord n (L ((F.coord n).symm (F.coord n u))) = _
  erw [AddEquiv.symm_apply_apply]
  split
  next hi =>
    have z : L u = 0 := by
      let H := relativeHomologyFunctor ℤ ℤ (n : ℤ)
      let f := onLayer F.B R.B (CellularMap.id _) (stableProjection F h R) n
      have hz : ∀ x, (diskMap F.B n a ≫ f).map x ∈ (layer R.B n).subspace := by
        intro x
        apply Or.inl
        rw [R.carrier]
        change DeckSpec.projection p b (characteristic _ n a.val x.down) ∈ C.carrier
        unfold a
        rw [F.chart,(k n i).property]
        exact P202.Topology.CellularApproximation.selected_disk_mem C _ hi _
      change (H.map (diskMap F.B n a) ≫ H.map f) (ω n 1) = 0
      rw [← H.map_comp]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (killed ℤ ℤ _ hz n)) (ω n 1)
    erw [z,map_zero]
  next hi =>
    let j : RelCell C n := ⟨i.val,hi⟩
    let v := R.idx n ⟨j,k n (survivor h j)⟩
    have eq : L u = diskClass R.B n v (ω n) := by
      apply DeckChains.push_disk
      intro z
      unfold a v
      rw [F.chart,R.chart]
      rfl
    rw [eq]
    exact R.gen n j

theorem dropRead (n : ℕ) (x : Rows b A n) (j : RelCell C n) :
    dropRows F h R n x j = x (survivor h j) := by
  let L := layerPush F.B R.B (CellularMap.id _) (stableProjection F h R) n
  have equiv (g : Pi1 Z b) (x : Rows b A n) :
      dropRows F h R n (MonoidAlgebra.single g (1 : ℤ) • x) =
        MonoidAlgebra.single g (1 : ℤ) • dropRows F h R n x := by
    have eq : leftC F.action g n ≫ L = L ≫ leftC R.action g n := by
      unfold leftC L layerPush
      rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
      congr 1
      apply PairMap.ext
      ext z
      apply Subtype.ext
      exact (F.acts g z.val).trans (R.acts g z.val).symm
    obtain ⟨y,rfl⟩ := (F.coord n).surjective x
    erw [← F.equivariant]
    change R.coord n (L ((F.coord n).symm _)) = _ • R.coord n (L ((F.coord n).symm _))
    erw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,← R.equivariant]
    exact congrArg (R.coord n) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) y)
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,Finsupp.add_apply,ha,hb]
  | single i r =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [Finsupp.single_add,map_add,Finsupp.add_apply,ha,hb]
    | single g z =>
      have eq : Finsupp.single i (MonoidAlgebra.single g z) =
          z • MonoidAlgebra.single g (1 : ℤ) • (Finsupp.single i 1 : Rows b A n) := by
        rw [Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.smul_single,
          MonoidAlgebra.smul_single',mul_one]
      rw [eq,map_zsmul,equiv,dropGenerator]
      simp only [Finsupp.smul_apply]
      split
      next hi =>
        have ne : i ≠ survivor h j := by rintro rfl; exact j.property hi
        simp [ne]
      next hi =>
        have iff : (⟨i.val,hi⟩ : RelCell C n) = j ↔ i = survivor h j :=
          by rw [Subtype.ext_iff,Subtype.ext_iff]; rfl
        simp [Finsupp.single_apply,iff]

theorem dropBoundary (n : ℕ) (x : Rows b A (n+1)) (j : RelCell C n) :
    F.diff n x (survivor h j) = R.diff n (dropRows F h R (n+1) x) j := by
  obtain ⟨y,rfl⟩ := (F.coord (n+1)).surjective x
  rw [← dropRead F h R,F.boundary_eq]
  let L := fun m => layerPush F.B R.B (CellularMap.id _) (stableProjection F h R) m
  have eq (m : ℕ) z : dropRows F h R m (F.coord m z) = R.coord m (L m z) :=
    congrArg (fun w => R.coord m (L m w)) ((F.coord m).symm_apply_apply z)
  erw [eq,eq,R.boundary_eq]
  exact congrArg (fun w => R.coord n w j) (DeckChains.Sweep.top_boundary
    (chainMapOf F.B R.B ℤ ℤ (CellularMap.id _) (stableProjection F h R)) n y).symm

end Projection


section Weights
open SimpleMaps.Transport
open scoped MonoidAlgebra
variable {G : Type} [Group G]

def rescale {n : ℕ} (w : Fin n → Weight G) :
    (Fin n → ℤ[G]) ≃ₗ[ℤ[G]] (Fin n → ℤ[G]) where
  toFun x i := x i * unit (w i)
  invFun x i := x i * unit (w i)⁻¹
  left_inv x := by funext i; dsimp only; rw [mul_assoc,timesInv,mul_one]
  right_inv x := by
    funext i
    dsimp only
    rw [mul_assoc,show unit (w i)⁻¹ * unit (w i) = 1 by
      simpa only [inv_inv] using timesInv (w i)⁻¹,mul_one]
  map_add' x y := by funext i; exact add_mul _ _ _
  map_smul' a x := by funext i; exact mul_assoc _ _ _

theorem reweight (K : BasedComplex Unit) (w : ∀ i, Fin (K.r i) → Weight G) :
    ∃ V : BasedComplex G, IntegralFiltration V ∧
    ∃ e : ∀ i, Fin (K.r i) ≃ Fin (V.r i),
    ∀ i j k, unit (w (i+1) j) * V.d i (Pi.single (e (i+1) j) 1) (e i k) =
      extendMap (1 : Unit →* G) (K.d i) (Pi.single j 1) k * unit (w i k) := by
  let U := extended (1 : Unit →* G) K
  let f := fun i => rescale (w i)
  let d := fun i => (f i).toLinearMap.comp ((U.d i).comp (f (i+1)).symm.toLinearMap)
  have commute (i) x : d i (f (i+1) x) = f i (U.d i x) := by
    change f i (U.d i ((f (i+1)).symm (f (i+1) x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have ex (i) : LinearMap.ker (d i) = LinearMap.range (d (i+1)) := by
    ext x
    obtain ⟨y,rfl⟩ := (f (i+1)).surjective x
    have iff (y : U.V (i+1)) : U.d i y = 0 ↔ ∃ z, U.d (i+1) z = y := by
      rw [← LinearMap.mem_ker,U.exactAt,LinearMap.mem_range]
    rw [LinearMap.mem_ker,commute,LinearMap.mem_range]
    refine (map_eq_zero_iff _ (f i).injective).trans ((iff y).trans ?_)
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,commute (i+1) z⟩
    · rintro ⟨z,hz⟩
      obtain ⟨a,rfl⟩ := (f (i+1+1)).surjective z
      rw [commute] at hz
      exact ⟨a,(f (i+1)).injective hz⟩
  let V := BasedComplex.ofBounded K.r K.bounded d ex
  have entry (i) (j : Fin (K.r (i+1))) (k : Fin (K.r i)) :
      unit (w (i+1) j) * d i (Pi.single j 1) k =
        extendMap (1 : Unit →* G) (K.d i) (Pi.single j 1) k * unit (w i k) := by
    have he : f (i+1) (Pi.single j 1) = unit (w (i+1) j) • Pi.single j 1 := by
      funext t
      by_cases ht : t = j <;> simp [f,rescale,ht]
    have h := commute i (Pi.single j 1)
    rw [he,map_smul] at h
    exact congrFun h k
  refine ⟨V,.integral K (1 : Unit →* G) ⟨fun _ => Equiv.refl _,w,?_⟩,fun _ => Equiv.refl _,entry⟩
  intro i j k
  exact (entry i j k).trans (congrArg (fun t => t * unit (w i k))
    (extendEntry (1 : Unit →* G) (K.d i) j k))

end Weights


section Supported
open scoped MonoidAlgebra
open SimpleMaps
variable {Z : Type} [TopologicalSpace Z] {p : C(Y,Z)} {b : Z}
    {A : Subcomplex Y} {ω : ∀ n, DiskOrientation.{0} n} {k : Choices p b A}
    [CWStructure (DeckSpec.Space p b)] (F : Frame p b A ω k)

def write {J R : Type} [Ring R] {m : ℕ} (j : Fin m → J) :
    (Fin m → R) →ₗ[R] (J →₀ R) :=
  (Finsupp.lmapDomain R R j).comp (Finsupp.linearEquivFunOnFinite R R _).symm.toLinearMap

theorem writeAt {J R : Type} [Ring R] {m : ℕ} {j : Fin m → J} (hj : Function.Injective j)
    (x : Fin m → R) (i : Fin m) : write j x (j i) = x i := by
  exact Finsupp.mapDomain_apply_of_injective hj
    ((Finsupp.linearEquivFunOnFinite R R _).symm x) i |>.trans
      (congrFun ((Finsupp.linearEquivFunOnFinite R R _).apply_symm_apply x) i)

theorem writeSingle {J R : Type} [Ring R] {m : ℕ} (j : Fin m → J) (i : Fin m) :
    write j (Pi.single i (1 : R)) = Finsupp.single (j i) 1 := by
  have eq : (Finsupp.linearEquivFunOnFinite R R _).symm (Pi.single i 1) =
      Finsupp.single i 1 := by
    apply (Finsupp.linearEquivFunOnFinite R R _).injective
    rw [LinearEquiv.apply_symm_apply]
    funext l
    change (Pi.single i 1 : Fin m → R) l = (Finsupp.single i 1 : Fin m →₀ R) l
    simp [Pi.single_apply,Finsupp.single_apply,eq_comm]
  simp only [write,LinearMap.comp_apply,LinearEquiv.coe_coe,eq,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

def selected (S : Set Y) (n : ℕ) (j : RelCell A n) : Prop :=
  interiorMap Y n j.val ⟨0,by simp⟩ ∈ S

structure Listing (A : Subcomplex Y) (S : Set Y) (r : ℤ → ℕ) where
  neg : ∀ i, i < 0 → r i = 0
  j : ∀ n : ℕ, Fin (r n) → RelCell A n
  inj : ∀ n, Function.Injective (j n)
  covers : ∀ n i, i ∈ range (j n) ↔ selected S n i

include F in
theorem restrictDifferential {C : Subcomplex Y}
    (h : A.carrier ⊆ C.carrier)
    (R : Frame p b C ω (fun _ i => k _ (survivor h i)))
    {r : ℤ → ℕ} (a : Listing A C.carrier r) :
    ∃ d : ∀ i, (Fin (r (i+1)) → ℤ[Pi1 Z b]) →ₗ[ℤ[Pi1 Z b]] (Fin (r i) → ℤ[Pi1 Z b]),
      (∀ i x, d i (d (i+1) x) = 0) ∧
      ∀ (n : ℕ) i j, d n (Pi.single i 1) j =
        F.diff n (Finsupp.single (a.j (n+1) i) 1) (a.j n j) := by
  let d : ∀ i, (Fin (r (i+1)) → ℤ[Pi1 Z b]) →ₗ[ℤ[Pi1 Z b]] (Fin (r i) → ℤ[Pi1 Z b])
    | .ofNat n => LinearMap.pi fun i => (Finsupp.lapply (a.j n i)).comp
        ((F.diff n).comp (write (a.j (n+1))))
    | .negSucc _ => 0
  have entry (n : ℕ) (i : Fin (r (n+1))) (j : Fin (r n)) :
      d n (Pi.single i 1) j = F.diff n (Finsupp.single (a.j (n+1) i) 1) (a.j n j) := by
    change F.diff n (write (a.j (n+1)) (Pi.single i 1)) (a.j n j) = _
    rw [writeSingle]
  have comm (n : ℕ) :
      (write (a.j n)).comp (d n) = (F.diff n).comp (write (a.j (n+1))) := by
    apply (Pi.basisFun ℤ[Pi1 Z b] _).ext
    intro i
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,writeSingle]
    ext1 j
    by_cases hj : j ∈ range (a.j n)
    · obtain ⟨u,rfl⟩ := hj
      rw [writeAt (a.inj n),entry]
    have out : j.val ∉ C.cells n := fun hm => hj ((a.covers n j).mpr
      ((DeckChains.cell_mem C j.val _).mp hm))
    have inside : (a.j (n+1) i).val ∈ C.cells (n+1) :=
      (DeckChains.cell_mem C _ _).mpr ((a.covers _ _).mp (mem_range_self i))
    have z := dropBoundary F h R n (Finsupp.single (a.j (n+1) i) 1) ⟨j.val,out⟩
    rw [dropGenerator,dite_eq_left inside,map_zero,Finsupp.zero_apply] at z
    exact (Finsupp.mapDomain_of_notMem_range _ j hj).trans z.symm
  refine ⟨d,?_,entry⟩
  rintro (n|n) x
  · have eq (m : ℕ) y : write (a.j m) (d m y) = F.diff m (write (a.j (m+1)) y) :=
      DFunLike.congr_fun (comm m) y
    funext j
    change d n (d (n+1) x) j = 0
    rw [← writeAt (a.inj n) (d n (d (n+1) x)) j,eq]
    erw [eq (n+1),GeometryRows.diff_sq]
    rfl
  · rfl

end Supported


section Join
open SimpleMaps
open private joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
open scoped MonoidAlgebra
variable {G : Type} [Group G] (U V : BasedComplex G)

def jointRank (i : ℤ) := U.r i + V.r i
def perm (i : ℤ) : Fin (U.r i) ⊕ Fin (V.r i) ≃ Fin (jointRank U V i) :=
  finSumFinEquiv
theorem boundedJoint : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → jointRank U V i = 0 := by
  obtain ⟨l,h,hu⟩ := U.bounded
  obtain ⟨a,b,hv⟩ := V.bounded
  refine ⟨min l a,max h b,fun i hi => ?_⟩
  unfold jointRank
  rw [hu _ (by omega),hv _ (by omega)]

theorem glueMatrix (hu : IntegralFiltration U) (hv : IntegralFiltration V)
    (d : ∀ i, (Fin (jointRank U V (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (jointRank U V i) → ℤ[G]))
    (dd : ∀ i x, d i (d (i+1) x) = 0)
    (neg : ∀ i, i < 0 → jointRank U V i = 0)
    (ll : ∀ (n : ℕ) j k, d n (Pi.single (perm U V (n+1) (.inl j)) 1)
      (perm U V n (.inl k)) = U.d n (Pi.single j 1) k)
    (lr : ∀ (n : ℕ) j k, d n (Pi.single (perm U V (n+1) (.inl j)) 1)
      (perm U V n (.inr k)) = 0)
    (rr : ∀ (n : ℕ) j k, d n (Pi.single (perm U V (n+1) (.inr j)) 1)
      (perm U V n (.inr k)) = V.d n (Pi.single j 1) k) :
    ∃ he : ∀ i, LinearMap.ker (d i) = LinearMap.range (d (i+1)),
      IntegralFiltration (BasedComplex.ofBounded _ (boundedJoint U V) d he) := by
  let T : Chains G := ⟨_,boundedJoint U V,d,dd⟩
  let e := fun i => joinRows (G := G) (perm U V i)
  have left (i : ℤ) x y j : e i (x,y) (perm U V i (.inl j)) = x j := by
    simp [e,joinRows]
  have right (i : ℤ) x y j : e i (x,y) (perm U V i (.inr j)) = y j := by
    simp [e,joinRows]
  have read (i : ℤ) z j : ((e i).symm z).2 j = z (perm U V i (.inr j)) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (e i).surjective z
    rw [LinearEquiv.symm_apply_apply,right]
  have ci (i : ℤ) x : d i (e (i+1) (x,0)) = e i (U.d i x,0) := by
    suffices (d i).comp ((e (i+1)).toLinearMap.comp (LinearMap.inl _ _ _)) =
        (e i).toLinearMap.comp ((LinearMap.inl _ _ _).comp (U.d i)) from
      DFunLike.congr_fun this x
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.inl_apply,LinearEquiv.coe_coe]
    rw [(joinBasis (perm U V (i+1))).1]
    funext k
    cases i with
    | negSucc m =>
      have hh := neg (.negSucc m) (by omega)
      have hk := k.isLt
      omega
    | ofNat n =>
      obtain ⟨a,rfl⟩ := (perm U V n).surjective k
      cases a with
      | inl a => erw [left]; exact ll n j a
      | inr a => erw [right]; exact lr n j a
  have cq (i : ℤ) z : ((e i).symm (d i z)).2 = V.d i ((e (i+1)).symm z).2 := by
    let proj := fun m => (LinearMap.snd ℤ[G] (U.V m) (V.V m)).comp (e m).symm.toLinearMap
    suffices (proj i).comp (d i) = (V.d i).comp (proj (i+1)) from DFunLike.congr_fun this z
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    obtain ⟨a,rfl⟩ := (perm U V (i+1)).surjective j
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,proj,LinearMap.snd_apply,LinearEquiv.coe_coe]
    cases a with
    | inl a =>
      rw [← (joinBasis (G := G) (perm U V (i+1))).1]
      change ((e i).symm (d i (e (i+1) _))).2 = V.d i ((e (i+1)).symm (e (i+1) _)).2
      rw [ci,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,map_zero]
    | inr a =>
      have hs : ((e (i+1)).symm (Pi.single (perm U V (i+1) (.inr a)) 1)).2 =
          Pi.single a 1 := by
        rw [← (joinBasis (G := G) (perm U V (i+1))).2]
        exact congrArg Prod.snd ((e (i+1)).symm_apply_apply _)
      rw [hs]
      funext k
      rw [read]
      cases i with
      | negSucc m =>
        have hh := neg (.negSucc m) (by omega)
        unfold jointRank at hh
        have hk := k.isLt
        omega
      | ofNat n => exact rr n a k
  exact glue T hu hv e ci cq (fun i => ⟨perm U V i,joinBasis _⟩)

end Join


section Build
open SimpleMaps
variable {Z : Type} [TopologicalSpace Z] {p : C(Y,Z)} {b : Z}
    {A : Subcomplex Y} {ω : ∀ n, DiskOrientation.{0} n} {k : Choices p b A}
    [CWStructure (DeckSpec.Space p b)] (F : Frame p b A ω k)

/-- A based complex whose boundary entries agree with the ambient lifted
    differential on precisely the relative cells selected by S. -/
structure Piece (S : Set Y) where
  K : BasedComplex (Pi1 Z b)
  fil : IntegralFiltration K
  a : Listing A S K.r
  entry : ∀ (n : ℕ) i j, K.d n (Pi.single i 1) j =
    F.diff n (Finsupp.single (a.j (n+1) i) 1) (a.j n j)

theorem selectedIff (C : Subcomplex Y) (n : ℕ) (j : RelCell A n) :
    selected C.carrier n j ↔ j.val ∈ C.cells n :=
  (DeckChains.cell_mem C j.val _).symm

theorem subFinite [Finite (Σ n, Cell Y n)] (B : Subcomplex Y) :
    letI := subcomplexCWStructure B
    Finite (Σ n, Cell B n) := by
  letI := subcomplexCWStructure B
  exact Finite.of_injective (fun x : Σ n, B.cells n => (⟨x.1,x.2.val⟩ : Σ n, Cell Y n))
    (Function.Injective.sigma_map Function.injective_id (fun _ => Subtype.val_injective))

variable {C : Subcomplex Y} (h : A.carrier ⊆ C.carrier)
    (R : Frame p b C ω (fun _ i => k _ (survivor h i)))
    (B : Subcomplex Y) (l : C(B,DeckSpec.Space p b)) (hl : ∀ x, (l x).val.1 = x.val)

local instance restrictBuild : CWStructure B.carrier := subcomplexCWStructure B

theorem freshRange (D : Subcomplex B) (hd : D.carrier = Subtype.val ⁻¹' C.carrier)
    (n : ℕ) (i : RelCell A n) :
    i ∈ range (fun u => survivor h (ambient B D hd n u)) ↔
      selected (B.carrier \ C.carrier) n i := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨(DeckChains.cell_mem B _ _).mp (show B.cells n from u.val).property,
      fun hx => (ambient B D hd n u).property ((DeckChains.cell_mem C _ _).mpr hx)⟩
  · rintro ⟨hb,hc⟩
    let j : B.cells n := ⟨i.val,(DeckChains.cell_mem B _ _).mpr hb⟩
    refine ⟨⟨j,?_⟩,rfl⟩
    intro hj
    apply hc
    exact hd.subset ((DeckChains.cell_mem D j ⟨0,by simp⟩).mp hj)

include R hl in
set_option maxHeartbeats 1400000 in
theorem fresh [Finite (Σ n, Cell Y n)]
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (D : Subcomplex B) (hd : D.carrier = Subtype.val ⁻¹' C.carrier)
    (ac : ∀ n, (complex D ℤ ℤ).ExactAt n) :
    Nonempty (Piece F (B.carrier \ C.carrier)) := by
  letI : Finite (Σ n, Cell B n) := subFinite B
  obtain ⟨M⟩ := model D ω ac
  obtain ⟨g,hg⟩ := layerMatrix R B l hl D hd hp M
  let w : ∀ i, Fin (M.K.r i) → Transport.Weight (Pi1 Z b)
    | .ofNat n => fun j => (1,g n j)
    | .negSucc _ => fun _ => (1,1)
  obtain ⟨V,fil,e,he⟩ := reweight M.K w
  let j (n : ℕ) (i : Fin (V.r n)) :=
    survivor h (ambient B D hd n (M.idx n ((e n).symm i)))
  have inj (n : ℕ) : Function.Injective (j n) := by
    intro i r h₁
    apply (e n).symm.injective
    apply (M.idx n).injective
    apply ambientInj B D hd n
    exact Subtype.ext (congrArg (fun c : RelCell A n => c.val) h₁)
  have covers (n : ℕ) i : i ∈ range (j n) ↔ selected (B.carrier \ C.carrier) n i := by
    rw [← freshRange h B D hd n i]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨M.idx n ((e n).symm x),rfl⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨x,rfl⟩ := (M.idx n).surjective u
      exact ⟨e n x,by simp [j]⟩
  have neg (i) (hi : i < 0) : V.r i = 0 := by
    simpa [M.neg i hi] using (Fintype.card_congr (e i)).symm
  refine ⟨⟨V,fil,⟨neg,j,inj,covers⟩,?_⟩⟩
  intro n i r
  obtain ⟨x,rfl⟩ := (e (n+1)).surjective i
  obtain ⟨y,rfl⟩ := (e n).surjective r
  let t (m : ℕ) a := ambient B D hd m (M.idx m a)
  have je (m : ℕ) a : j m (e m a) = survivor h (t m a) := by simp [j,t]
  change V.d n (Pi.single (e (n+1) x) 1) (e n y) =
    F.diff n (Finsupp.single (j (n+1) (e (n+1) x)) 1) (j n (e n y))
  erw [je (n+1) x,je n y,dropBoundary F h R,dropGenerator]
  erw [dite_eq_right (t (n+1) x).property]
  have eq := (he n x y).trans (hg n x y).symm
  let v := w (n+1) x
  have inv : Transport.unit v⁻¹ * Transport.unit v = 1 := by
    simpa only [inv_inv] using Transport.timesInv v⁻¹
  have cancel {a d : DeckSpec.RingOf (Pi1 Z b)} (hh : Transport.unit v * a =
      Transport.unit v * d) : a = d := by
    have h' := congrArg (fun z => Transport.unit v⁻¹ * z) hh
    simpa only [← mul_assoc,inv,one_mul] using h'
  exact cancel eq

end Build

section Union
open SimpleMaps
variable {Z : Type} [TopologicalSpace Z] {p : C(Y,Z)} {b : Z}
    {A : Subcomplex Y} {ω : ∀ n, DiskOrientation.{0} n} {k : Choices p b A}
    [CWStructure (DeckSpec.Space p b)] {F : Frame p b A ω k}
    {B C : Subcomplex Y} (U : Piece F C.carrier) (V : Piece F (B.carrier \ C.carrier))

def jointIndex (n : ℕ) : Fin (jointRank U.K V.K n) → RelCell A n :=
  fun i => Sum.elim (U.a.j n) (V.a.j n) ((perm U.K V.K n).symm i)

theorem jointLeft (n : ℕ) i : jointIndex U V n (perm U.K V.K n (.inl i)) = U.a.j n i := by
  simp [jointIndex]
theorem jointRight (n : ℕ) i : jointIndex U V n (perm U.K V.K n (.inr i)) = V.a.j n i := by
  simp [jointIndex]

def combined : Listing A (C.carrier ∪ B.carrier) (jointRank U.K V.K) where
  neg i hi := by simp [jointRank,U.a.neg i hi,V.a.neg i hi]
  j := jointIndex U V
  inj n := by
    have dis (i j) : U.a.j n i ≠ V.a.j n j := by
      intro eq
      have hc := (U.a.covers n _).mp (mem_range_self i)
      rw [eq] at hc
      exact ((V.a.covers n _).mp (mem_range_self j)).2 hc
    intro i j eq
    obtain ⟨a,rfl⟩ := (perm U.K V.K n).surjective i
    obtain ⟨d,rfl⟩ := (perm U.K V.K n).surjective j
    cases a <;> cases d <;> simp only [jointLeft,jointRight] at eq
    · rw [U.a.inj n eq]
    · exact (dis _ _ eq).elim
    · exact (dis _ _ eq.symm).elim
    · rw [V.a.inj n eq]
  covers n i := by
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨a,rfl⟩ := (perm U.K V.K n).surjective j
      cases a with
      | inl a =>
        rw [jointLeft]
        exact Or.inl ((U.a.covers n _).mp (mem_range_self a))
      | inr a =>
        rw [jointRight]
        exact Or.inr ((V.a.covers n _).mp (mem_range_self a)).1
    · intro hi
      by_cases hc : selected C.carrier n i
      · obtain ⟨j,rfl⟩ := (U.a.covers n i).mpr hc
        exact ⟨_,jointLeft U V n j⟩
      obtain ⟨j,rfl⟩ := (V.a.covers n i).mpr ⟨hi.resolve_left hc,hc⟩
      exact ⟨_,jointRight U V n j⟩


include U V in
set_option maxHeartbeats 1400000 in
theorem merge (h : A.carrier ⊆ C.carrier)
    (R : Frame p b C ω (fun _ i => k _ (survivor h i)))
    (T : Subcomplex Y) (ht : T.carrier = C.carrier ∪ B.carrier)
    (htA : A.carrier ⊆ T.carrier)
    (Q : Frame p b T ω (fun _ i => k _ (survivor htA i))) :
    Nonempty (Piece F T.carrier) := by
  let a : Listing A T.carrier (jointRank U.K V.K) :=
    ⟨(combined U V).neg,jointIndex U V,(combined U V).inj,by rw [ht]; exact (combined U V).covers⟩
  obtain ⟨d,dd,hd⟩ := restrictDifferential F htA Q a
  have entry (n : ℕ) i j : d n (Pi.single i 1) j =
      F.diff n (Finsupp.single (jointIndex U V (n+1) i) 1) (jointIndex U V n j) :=
    hd n i j
  suffices ∃ he : ∀ i, LinearMap.ker (d i) = LinearMap.range (d (i+1)),
      IntegralFiltration (BasedComplex.ofBounded _ (boundedJoint U.K V.K) d he) by
    obtain ⟨he,fil⟩ := this
    exact ⟨⟨_,fil,a,hd⟩⟩
  apply glueMatrix U.K V.K U.fil V.fil d dd a.neg
  · intro n i j
    erw [entry,jointLeft U V (n+1) i,jointLeft U V n j,U.entry]
  · intro n i j
    erw [entry,jointLeft U V (n+1) i,jointRight U V n j]
    have inside := (selectedIff C (n+1) (U.a.j (n+1) i)).mp ((U.a.covers (n+1) _).mp (mem_range_self i))
    have out : (V.a.j n j).val ∉ C.cells n :=
      fun hj => ((V.a.covers n _).mp (mem_range_self j)).2 ((selectedIff C n (V.a.j n j)).mpr hj)
    have eq := dropBoundary F h R n (Finsupp.single (U.a.j (n+1) i) 1) ⟨(V.a.j n j).val,out⟩
    rw [dropGenerator,dite_eq_left inside,map_zero,Finsupp.zero_apply] at eq
    exact eq
  · intro n i j
    erw [entry,jointRight U V (n+1) i,jointRight U V n j,V.entry]

end Union

section Finish
open SimpleMaps
variable {Z : Type} [TopologicalSpace Z] {p : C(Y,Z)} {b : Z}
    {A : Subcomplex Y} {ω : ∀ n, DiskOrientation.{0} n} {k : Choices p b A}
    [CWStructure (DeckSpec.Space p b)] (F : Frame p b A ω k)

def zeroComplex : BasedComplex Unit :=
  BasedComplex.ofBounded (fun _ => 0) ⟨0,0,fun _ _ => rfl⟩ (fun _ => 0)
    (by intro i; ext x; rw [LinearMap.mem_ker,LinearMap.mem_range]; exact
      ⟨fun _ => ⟨0,Subsingleton.elim _ _⟩,fun _ => rfl⟩)

theorem bottomPiece : Nonempty (Piece F A.carrier) := by
  let U := extended (1 : Unit →* Pi1 Z b) zeroComplex
  have a : Listing A A.carrier U.r := by
    refine ⟨fun _ _ => rfl,fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i,?_⟩
    intro n i
    rw [selectedIff]
    exact ⟨by rintro ⟨j,_⟩; exact Fin.elim0 j,fun hi => (i.property hi).elim⟩
  exact ⟨⟨U,extendedIntegral _ _,a,fun _ i => Fin.elim0 i⟩⟩

theorem unionSubcomplex (B C : Subcomplex Y) :
    ∃ T : Subcomplex Y, T.carrier = C.carrier ∪ B.carrier := by
  apply carrierOfCells _ ((P202.Topology.subcomplexClosed C).union
    (P202.Topology.subcomplexClosed B))
  rintro n i ⟨x,⟨z,rfl⟩,hx⟩ y ⟨w,rfl⟩
  exact Or.imp (fun h => (DeckChains.cell_mem C i w).mp ((DeckChains.cell_mem C i z).mpr h))
    (fun h => (DeckChains.cell_mem B i w).mp ((DeckChains.cell_mem B i z).mpr h)) hx

theorem contains {E : Type} [TopologicalSpace E] {q : E → Y} {S : Set Y}
    (f : FilteredPair q A S) : A.carrier ⊆ S := by
  induction f with
  | bottom => exact Subset.rfl
  | attach _ _ _ _ _ _ ih => exact ih.trans subset_union_left

theorem buildPiece [Finite (Σ n, Cell Y n)]
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (frames : ∀ (C : Subcomplex Y) (k' : Choices p b C), Nonempty (Frame p b C ω k'))
    {S : Set Y} (f : FilteredPair (DeckSpec.projection p b) A S) :
    Nonempty (Piece F S) := by
  induction f with
  | bottom => exact bottomPiece F
  | attach C B prev l hl ac ih =>
    letI := subcomplexCWStructure B
    obtain ⟨U⟩ := ih
    have h := contains prev
    obtain ⟨R⟩ := frames C (fun _ i => k _ (survivor h i))
    obtain ⟨D,hd,ex⟩ := ac
    obtain ⟨V⟩ := fresh F h R B l hl hp D hd ex
    obtain ⟨T,ht⟩ := unionSubcomplex B C
    have htA : A.carrier ⊆ T.carrier := h.trans (subset_union_left.trans ht.symm.subset)
    obtain ⟨Q⟩ := frames T (fun _ i => k _ (survivor htA i))
    rw [← ht]
    exact merge U V h R T ht htA Q

theorem present (U : Piece F univ) : Presents A p b U.K := by
  have bij (n : ℕ) : Function.Bijective (U.a.j n) :=
    ⟨U.a.inj n,fun i => (U.a.covers n i).mpr (mem_univ _)⟩
  refine ⟨U.a.neg,ω,k,‹CWStructure (DeckSpec.Space p b)›,F,
    fun n => Equiv.ofBijective _ (bij n),fun _ _ => 1,?_⟩
  intro n i j
  simp only [inv_one,Units.val_one,one_smul]
  exact U.entry n i j
end Finish

end Prisms

/-- Vanishing torsion of a triangulated product modulo its bottom,
    for every pulled-back cover in the shared specification. -/
theorem prism : prismSpec := by
  apply Prisms.prismOfAssembly
  intro Y Z _ _ _ _ A p b hp f
  obtain ⟨W,frames⟩ := DeckChains.frames p b hp
  let k : DeckSpec.Choices p b A :=
    fun n i => Classical.choice ((DeckChains.coordinates p b hp A n).1 i)
  obtain ⟨F⟩ := frames A DeckChains.Sweep.ω k
  obtain ⟨U⟩ := Prisms.buildPiece F hp (fun C => frames C DeckChains.Sweep.ω) f
  exact ⟨U.K,Prisms.present F U,U.fil⟩

end IndexGeometry.TOP08.Subdivision
