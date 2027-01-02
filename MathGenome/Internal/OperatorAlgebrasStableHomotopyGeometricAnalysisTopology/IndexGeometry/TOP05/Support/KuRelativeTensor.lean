import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.KuRelativeTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuTensor
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBarRealizationComparison
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointTopology.Homotopy P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP05.KuRelativeTensor
open OrthogonalSpec ConfigurationSpec AssemblySpec StableGrass ConnectiveSpec
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

section Product
open KuTensor.Cells Set
variable [CWStructure X] [CWStructure Y]
attribute [local instance] KuTensor.Cells.cells

lemma locate (x : X) : ∃ i : Idx X, x ∈ openCell X i.1 i.2 := by
  have h := CWStructure.cover (X := X) ▸ mem_univ x
  obtain ⟨n,h⟩ := mem_iUnion.mp h
  obtain ⟨c,h⟩ := mem_iUnion.mp h
  exact ⟨⟨n,c⟩,h⟩

lemma uniqueCell (x : X) {i j : Idx X} (hi : x ∈ openCell X i.1 i.2)
    (hj : x ∈ openCell X j.1 j.2) : i = j :=
  (CWStructure.disjoint_interiors (X := X)).elim_set (mem_univ i) (mem_univ j) x hi hj

abbrev idx (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] := Σ n, PC X Y n

def joinCell (i : Idx X) (j : Idx Y) : idx X Y := ⟨_,⟨(i,j),rfl⟩⟩

lemma covers (z : X × Y) : ∃ c : idx X Y, z ∈ openCell (X × Y) c.1 c.2 := by
  obtain ⟨i,hi⟩ := locate z.1
  obtain ⟨j,hj⟩ := locate z.2
  exact ⟨joinCell i j,(KuTensor.Cells.mem _ _ _ _ z).mpr ⟨hi,hj⟩⟩

lemma lower (m n : ℕ) (i : Cell X m) (j : Cell Y n) (w : P202.Cellular.Sphere (m+n)) :
    boundaryMap (X × Y) _ (joinCell ⟨m,i⟩ ⟨n,j⟩).2 w ∈ skeletonLT (X × Y) (m+n) := by
  let d := (disks m n).choose
  let u := d (boundaryInclusion _ w)
  obtain ⟨r,b,hb,hr,er⟩ := face i u.1
  obtain ⟨s,c,hc,hs,es⟩ := face j u.2
  have lt : r+s < m+n := by
    by_contra! h
    obtain ⟨a,ha⟩ := er (by omega)
    obtain ⟨l,hl⟩ := es (by omega)
    let e := (disks m n).choose_spec.choose
    let z := e.symm (a,l)
    have eq : d (interiorInclusion _ z) = u := by
      rw [show d (interiorInclusion _ z) = _ from (disks m n).choose_spec.choose_spec z,
        show e z = (a,l) from e.apply_symm_apply _]
      exact Prod.ext ha hl
    have he : z.val = w.val := congrArg Subtype.val (d.injective eq)
    have hlt := Metric.mem_ball.mp z.property
    rw [he,Metric.mem_sphere.mp w.property] at hlt
    exact lt_irrefl _ hlt
  exact mem_iUnion.mpr ⟨r+s,mem_iUnion.mpr ⟨lt,mem_iUnion.mpr ⟨(joinCell ⟨r,b⟩ ⟨s,c⟩).2,
    (KuTensor.Cells.mem r s b c (characteristic X m i u.1,characteristic Y n j u.2)).mpr ⟨hb,hc⟩⟩⟩⟩

variable [Finite (Idx X)] [Finite (Idx Y)]
/-- Retain the actual product charts so the axes can be selected as cells. -/
@[instance_reducible] def productCW (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [Finite (Idx X)] [Finite (Idx Y)] :
    CWStructure (X × Y) := by
  classical
  letI : Finite (idx X Y) := Finite.of_surjective
    (fun p : Idx X × Idx Y => joinCell p.1 p.2) (by rintro ⟨_,⟨p,rfl⟩⟩; exact ⟨p,rfl⟩)
  letI := Fintype.ofFinite (idx X Y)
  apply P202.Topology.cwStructureOfWeak
  · rintro _ ⟨⟨⟨m,i⟩,⟨n,j⟩⟩,rfl⟩
    rw [KuTensor.Cells.interior]
    exact ((CWStructure.interior_embedding _ i).prodMap
      (CWStructure.interior_embedding _ j)).comp (disks m n).choose_spec.choose.isEmbedding
  · rintro ⟨_,⟨⟨i,j⟩,rfl⟩⟩ _ ⟨_,⟨⟨b,c⟩,rfl⟩⟩ _ h
    refine disjoint_left.mpr fun z hz hw => h ?_
    obtain ⟨hi,hj⟩ := (KuTensor.Cells.mem _ _ i.2 j.2 z).mp hz
    obtain ⟨hb,hc⟩ := (KuTensor.Cells.mem _ _ b.2 c.2 z).mp hw
    exact congrArg₂ joinCell (uniqueCell z.1 (i := i) (j := b) hi hb)
      (uniqueCell z.2 (i := j) (j := c) hj hc)
  · exact eq_univ_of_forall fun z => by
      obtain ⟨c,hc⟩ := covers z
      exact mem_iUnion₂.mpr ⟨_,_,hc⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩ w _
    exact lower _ _ i.2 j.2 w
  · intro n c
    refine ⟨Finset.univ,fun z _ => ?_⟩
    obtain ⟨b,hb⟩ := covers z
    exact mem_iUnion₂.mpr ⟨b,Finset.mem_univ _,hb⟩
  · intro B
    refine ⟨fun h _ i => h.preimage (characteristic _ _ i).continuous,fun h => ?_⟩
    let F (c : idx X Y) := characteristic (X × Y) _ c.2
    have he : (⋃ c, F c '' (F c ⁻¹' B)) = B := by
      refine Subset.antisymm (iUnion_subset fun c => image_preimage_subset _ _) ?_
      intro z hz
      obtain ⟨c,w,rfl⟩ := covers z
      exact mem_iUnion.mpr ⟨c,interiorInclusion _ w,hz,rfl⟩
    exact he ▸ isClosed_iUnion_of_finite fun c : idx X Y =>
      ((h _ c.2).isCompact.image (F c).continuous).isClosed

omit [Finite (Idx X)] in
lemma singletonCell {x : X} {i : Cell X 0} (hx : x ∈ openCell X 0 i)
    {u : X} (hu : u ∈ openCell X 0 i) : u = x := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hu
  rw [Subsingleton.elim p q]

lemma closedUnion [CWStructure Z] (B : Set Z) (hc : IsClosed B)
    (h : ∀ z ∈ B, ∃ n, ∃ i : Cell Z n, z ∈ openCell Z n i ∧ openCell Z n i ⊆ B) :
    ∃ A : Subcomplex Z, A.carrier = B := by
  let S := fun n => {i : Cell Z n | openCell Z n i ⊆ B}
  have e : (⋃ n, ⋃ i : S n, openCell Z n i.val) = B := by
    refine Subset.antisymm (iUnion_subset fun _ => iUnion_subset fun i => i.property) ?_
    intro z hz
    obtain ⟨n,i,hi,hs⟩ := h z hz
    exact mem_iUnion₂.mpr ⟨n,⟨i,hs⟩,hi⟩
  refine ⟨⟨S,?_⟩,e⟩
  intro n i hi
  rw [e]
  exact closure_minimal hi hc

lemma wedge {x : X} {y : Y} {i : Cell X 0} {j : Cell Y 0}
    (hx : x ∈ openCell X 0 i) (hy : y ∈ openCell Y 0 j) :
    letI := productCW X Y
    ∃ A : Subcomplex (X × Y), A.carrier = {z | z.1 = x ∨ z.2 = y} := by
  let := productCW X Y
  apply closedUnion _ ((isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const))
  rintro ⟨u,w⟩ (rfl|rfl)
  · obtain ⟨c,hc⟩ := locate w
    refine ⟨_,(joinCell ⟨0,i⟩ c).2,(KuTensor.Cells.mem _ _ i c.2 _).mpr ⟨hx,hc⟩,?_⟩
    exact fun z hz => Or.inl (singletonCell hx ((KuTensor.Cells.mem _ _ i c.2 z).mp hz).1)
  · obtain ⟨c,hc⟩ := locate u
    refine ⟨_,(joinCell c ⟨0,j⟩).2,(KuTensor.Cells.mem _ _ c.2 j _).mpr ⟨hc,hy⟩,?_⟩
    exact fun z hz => Or.inr (singletonCell hy ((KuTensor.Cells.mem _ _ c.2 j z).mp hz).2)
end Product

open KTheoryFoundations
open private loopMap_weakEquivalence from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBarRealizationComparison

abbrev Double := loops (loops (level 2))
variable (a : Action) (v : IsSpectrum (diagram a))
def stepMap : TopologyModelSpec.BasedMap (level 1).point (loops (level 2)).point :=
  let f := adjoint ((spectrum a v).obj.structureMap 1)
  ⟨f.hom,f.point_eq⟩

def step : C(D,Double) := (TopologyModelSpec.loopMap (stepMap a v)).map

lemma step_weak (hw : HPi.Spec.weakEquivalence
    (adjoint ((spectrum a v).obj.structureMap 1)).hom) : HPi.Spec.weakEquivalence (step a v) :=
  (Topology.whiteheadCompatibility _).mp
    (loopMap_weakEquivalence (A := TopCat.of (level 1)) (B := TopCat.of (loops (level 2)))
      (stepMap a v) ((Topology.whiteheadCompatibility _).mpr hw))

/-- The outer loop uses t. The new suspension coordinate s is the inner loop. -/
def atSq (p : Double) (s t : I) := asPath (asPath p t) s

lemma step_eval (p : D) (s t : I) :
    atSq (step a v p) s t = a (circle 1 s) (asPath p t) := rfl

def edge (s t : I) : Prop := s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1

lemma on_edge (p : Double) {s t : I} (h : edge s t) :
    atSq p s t = (level 2).point := by
  unfold atSq
  rcases h with rfl|rfl|rfl|rfl
  · exact Path.source _
  · exact Path.target _
  · rw [Path.source]; rfl
  · rw [Path.target]; rfl

lemma double_ext {p q : Double} (h : ∀ s t, atSq p s t = atSq q s t) : p = q :=
  loop_ext fun t => loop_ext fun s => h s t

def makeLoop {B : BasedSpace.{0}} (f : C(Z × I,B))
    (h₀ : ∀ z, f (z,0) = B.point) (h₁ : ∀ z, f (z,1) = B.point) : C(Z,loops B) :=
  ⟨fun z => ⟨f.curry z,h₀ z,h₁ z⟩,continuous_induced_rng.mpr f.curry.continuous⟩

def pack (f : C((Z × I) × I,level 2))
    (h : ∀ z s t, edge s t → f ((z,t),s) = (level 2).point) : C(Z,Double) :=
  makeLoop (B := loops (level 2))
    (makeLoop (B := level 2) f (fun z => h z.1 0 z.2 (.inl rfl))
      (fun z => h z.1 1 z.2 (.inr (.inl rfl))))
    (fun z => loop_ext fun s => h z s 0 (.inr (.inr (.inl rfl))))
    (fun z => loop_ext fun s => h z s 1 (.inr (.inr (.inr rfl))))

def squareMap (p : C(Z,Double)) : C(Z × I × I,level 2) :=
  ⟨fun z => atSq (p z.1) z.2.1 z.2.2, by
    have ev (B : BasedSpace.{0}) : Continuous (fun x : loops B × I => asPath x.1 x.2) :=
      (continuous_eval : Continuous (fun z : Path B.point B.point × I => z.1 z.2))
    exact (ev (level 2)).comp (((ev (loops (level 2))).comp
      ((p.continuous.comp continuous_fst).prodMk continuous_snd.snd)).prodMk continuous_snd.fst)⟩

lemma packHomotopy (p : C(Z × I × I,level 2)) (q : C(Z,Double))
    (H : p.HomotopicRel (squareMap q) {z | z.1 ∈ (∅ : Set Z) ∨ edge z.2.1 z.2.2}) :
    ∃ P : C(Z,Double), squareMap P = p ∧ P.Homotopic q := by
  obtain ⟨H⟩ := H
  let F : C(((I × Z) × I) × I,level 2) :=
    ⟨fun z => H (z.1.1.1,z.1.1.2,z.2,z.1.2),H.continuous.comp
      (continuous_fst.fst.fst.prodMk (continuous_fst.fst.snd.prodMk
        (continuous_snd.prodMk continuous_fst.snd)))⟩
  have hf : ∀ z s t, edge s t → F ((z,t),s) = (level 2).point := by
    intro z s t he
    exact (H.eq_snd z.1 (x := (z.2,s,t)) (.inr he)).trans (on_edge _ he)
  let G := pack F hf
  refine ⟨G.comp ⟨fun z => (0,z),continuous_const.prodMk continuous_id⟩,
    ContinuousMap.ext (fun z => H.apply_zero z),⟨⟨G,fun _ => rfl,?_⟩⟩⟩
  intro z
  exact double_ext fun s t => H.apply_one (z,s,t)

lemma unpackHomotopy {P Q : C(Z,Double)} {B : Set Z} (H : P.HomotopicRel Q B) :
    (squareMap P).HomotopicRel (squareMap Q) {z | z.1 ∈ B ∨ edge z.2.1 z.2.2} := by
  obtain ⟨H⟩ := H
  let F : C(I × Z × I × I,level 2) :=
    ⟨fun z => atSq (H (z.1,z.2.1)) z.2.2.1 z.2.2.2,
      (squareMap H.toHomotopy.toContinuousMap).continuous.comp
        ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)⟩
  refine ⟨⟨⟨F,?_,?_⟩,?_⟩⟩
  · intro z
    exact congrArg (fun p => atSq p z.2.1 z.2.2) (H.apply_zero z.1)
  · intro z
    exact congrArg (fun p => atSq p z.2.1 z.2.2) (H.apply_one z.1)
  · intro u z hz
    rcases hz with h|h
    · exact congrArg (fun p => atSq p z.2.1 z.2.2) (H.eq_fst u h)
    · exact (on_edge (H (u,z.1)) h).trans (on_edge (P z.1) h).symm

lemma reflect [CWStructure Z] (hw : HPi.Spec.weakEquivalence (step a v))
    {g l : C(Z,D)} (h : ((step a v).comp g).Homotopic ((step a v).comp l)) :
    g.Homotopic l := by
  obtain ⟨F,hF,e⟩ := HWeakLift.free _ hw Z
  exact Quotient.exact (hF.1 ((e g).trans ((Quotient.sound h).trans (e l).symm)))

/-- Lift the square family with the constant lift prescribed on A. The free
homotopy supplied with the old representative identifies its class with
that of the relative lift by injectivity of postcomposition. -/
lemma improve (hw : HPi.Spec.weakEquivalence (step a v))
    [CWStructure Z] (A : Subcomplex Z) (p : C(Z × I × I,level 2)) (l : C(Z,D))
    (hp : ∀ z ∈ A.carrier, ∀ s t, p (z,s,t) = (level 2).point)
    (h : p.HomotopicRel (squareMap ((step a v).comp l))
      {z | z.1 ∈ (∅ : Set Z) ∨ edge z.2.1 z.2.2}) :
    ∃ k : C(Z,D), l.Homotopic k ∧ (∀ z ∈ A.carrier, k z = D.point) ∧
      p.HomotopicRel (squareMap ((step a v).comp k))
        {z | z.1 ∈ A.carrier ∨ edge z.2.1 z.2.2} := by
  obtain ⟨P,hP,H⟩ := packHomotopy _ _ h
  have agrees : ∀ z : A, step a v ((ContinuousMap.const A D.point) z) = P z.val := by
    intro z
    apply double_ext
    intro s t
    exact (v.based (circle 1 s)).trans ((congrArg (fun f : C(Z × I × I,level 2) => f (z.val,s,t)) hP).trans
      (hp z.val z.property s t)).symm
  obtain ⟨k,hk,K⟩ := HWeakLift.lift _ hw Z A P _ agrees
  refine ⟨k,reflect a v hw (H.symm.trans K.homotopic),fun z hz => hk ⟨z,hz⟩,?_⟩
  rw [← hP]
  exact unpackHomotopy K

theorem external : KuRelativeTensorSpec.externalType := by
  intro a v m ha hm hw R t hr ht X Y _ _ _ _ _ _ hx hy p q hp hq b c g k hg hk
  have un := KuTensor.unbased a v m ha hm R t hr ht X Y hx hy p q hp hq b c g k hg hk
  refine ⟨un,?_⟩
  rintro x y ⟨cx,fx,i,hi⟩ ⟨cy,fy,j,hj⟩ h₁ h₂
  obtain ⟨l,hl,P,Q,hP,hQ,H⟩ := un
  have eq : Q = squareMap ((step a v).comp l) :=
    ContinuousMap.ext fun z => hQ z.1 z.2.1 z.2.2
  subst Q
  let := productCW X Y
  obtain ⟨A,hA⟩ := wedge hi hj
  have zero : ∀ z ∈ A.carrier, ∀ s t, P (z,s,t) = (level 2).point := by
    rw [hA]
    rintro ⟨u,w⟩ (rfl|rfl) s t'
    · rw [hP,h₁]
      exact m.left _ _ _
    · rw [hP,h₂]
      exact m.right _ _ _
  obtain ⟨d,hd,hd₀,K⟩ := improve a v (step_weak a v (hw 1 Nat.one_pos)) A P l zero H
  rw [hA] at hd₀ K
  obtain ⟨_,_,_,_,_,_,_,_,_,cl⟩ := hr
  have C := (cl (X × Y) (KuTensor.finite_prod hx hy)).2.2
  exact ⟨d,C.2.2.2.1 _ _ _ hl hd,hd₀,P,_,hP,fun _ _ _ => rfl,K⟩

end IndexGeometry.TOP05.KuRelativeTensor
