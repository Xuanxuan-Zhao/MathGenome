import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCells
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.TorusHomology

noncomputable section
open P202.Cellular Set Topology P202.Topology
universe u
namespace JointTopology.Homotopy.HCells
open HCG HCGMaps
variable {ι : Type} [Fintype ι]

theorem ordering : Spec.ordering := by
  intro ι _ d n h
  exact ⟨Fintype.equivFinOfCardEq (by simpa [Fintype.card_sigma] using h)⟩

lemma rim {n : ℕ} (x : Disk n) : ‖x.val‖ = 1 ↔ ¬ ‖x.val‖ < 1 := by
  have h : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
  exact ⟨fun e => not_lt_of_ge e.ge, fun a => le_antisymm h (le_of_not_gt a)⟩

omit [Fintype ι] in
lemma splitDisk (q : Chart) (hq : Good q) (d : ι → ℕ) (n : ℕ)
    (e : (Σ i, Fin (d i)) ≃ Fin n) : ∃ h, Blocks q d n e h := by
  let f : Disk n → ∀ i, Disk (d i) := fun x i =>
    (q (d i)).symm (fun j => q n x (e ⟨i,j⟩))
  let g : (∀ i, Disk (d i)) → Disk n := fun y =>
    (q n).symm (fun k => q _ (y (e.symm k).1) (e.symm k).2)
  have hf (x i j) : q (d i) (f x i) j = q n x (e ⟨i,j⟩) := by simp [f]
  let h : Disk n ≃ₜ (∀ i, Disk (d i)) :=
    { toFun := f
      invFun := g
      left_inv := by
        intro x
        apply (q n).injective
        funext k
        simp [g,hf]
      right_inv := by
        intro y
        funext i
        apply (q (d i)).injective
        funext j
        rw [hf]
        simp only [g, Homeomorph.apply_symm_apply]
        exact congrArg (fun a : Σ i, Fin (d i) => q _ (y a.1) a.2) (e.symm_apply_apply ⟨i,j⟩)
      continuous_toFun := by unfold f; fun_prop
      continuous_invFun := by unfold g; fun_prop }
  refine ⟨h,hf,fun x => ?_⟩
  change _ ↔ ∃ i, ‖(f x i).val‖ = 1
  simp only [rim, ← hq _ _, hf, ← not_forall]
  apply not_congr
  rw [e.surjective.forall]
  exact ⟨fun a i j => a ⟨i,j⟩, fun a ⟨i,j⟩ => a i j⟩

theorem disks : Spec.disks := by
  choose q h using P202.Homology.TorusHomology.CubeParametrization.diskCubeParametrization
  exact ⟨q,h,fun _ _ => splitDisk q h⟩

open CellularApproximation.Cylinder HomotopyExtension

lemma selectCell {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (y : Y) :
    ∃ d : Σ n, Cell Y n, y ∈ openCell Y d.1 d.2 := by
  have hy : y ∈ ⋃ n, ⋃ c, openCell Y n c := by rw [CWStructure.cover]; trivial
  obtain ⟨n,c,h⟩ := mem_iUnion₂.mp hy
  exact ⟨⟨n,c⟩,h⟩

lemma whole {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (A : Subcomplex Y)
    {n} {c : Cell Y n} {y} (hy : y ∈ openCell Y n c) (ha : y ∈ A.carrier) :
    openCell Y n c ⊆ A.carrier :=
  fun _ h => mem_iUnion₂.mpr ⟨n,⟨c,selected_of_openCell_mem A c hy ha⟩,h⟩

theorem prism : Spec.prism.{u} := by
  intro X _ _
  let := cylinderCWStructure X
  refine ⟨this,cylinderCW_skeleton X,?_⟩
  intro A S hs
  have hc : IsClosed S := ((finite_singleton (1 : Interval) |>.insert 0).subset hs).isClosed
  apply exists_subcomplex_of_closed_cellUnion _
    ((hc.preimage continuous_fst).union ((CWTopology.closed A).preimage continuous_snd))
  intro z hz
  change z.1 ∈ S ∨ z.2 ∈ A.carrier at hz
  obtain ⟨⟨n,c⟩,h⟩ := selectCell z.2
  by_cases he : z.1 ∈ ({0,1} : Set Interval)
  · obtain ⟨b,hb⟩ : ∃ b, z.1 = endpoint b := by
      rcases he with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    refine ⟨n,CylinderCell.horizontal n b c,?_,?_⟩
    · rw [openCell_horizontal]; exact ⟨hb,h⟩
    intro w hw
    rw [openCell_horizontal] at hw
    exact hz.imp (fun a => show w.1 ∈ S from (show w.1 = z.1 from Eq.trans hw.1 hb.symm).symm ▸ a)
      (fun a => whole A h a hw.2)
  · refine ⟨n+1,CylinderCell.prism n c,?_,?_⟩
    · rw [openCell_prism]
      exact ⟨⟨lt_of_le_of_ne z.1.2.1 (fun e => he (Or.inl e.symm)),
        lt_of_le_of_ne z.1.2.2 (fun e => he (Or.inr e))⟩,h⟩
    intro w hw
    rw [openCell_prism] at hw
    exact Or.inr (whole A h (hz.resolve_left (fun a => he (hs a))) hw.2)

variable (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, CWStructure (X i)]
abbrev Parameters := ∀ n (c : Layer X n), Disk n ≃ₜ (∀ i, Disk (dim X c.val i))
variable (p : Parameters X)

local instance boxT2 : T2Space (Box X) :=
  T2Space.of_injective_continuous (forgetK (X := ∀ i, X i)).injective forgetContinuous

@[instance_reducible] def cells : CellStructure (Box X) where
  Cell := Layer X
  characteristic n c :=
    ⟨_,liftContinuous (f := fun z i => characteristic (X i) _ (c.val i).2 (p n c z i))
      (continuous_pi fun i => (characteristic (X i) _ _).continuous.comp
        ((continuous_apply i).comp (p n c).continuous))⟩

def Faces : Prop := ∀ n (c : Layer X n) (z : Disk n),
    ‖z.val‖ = 1 ↔ ∃ i, ‖(p n c z i).val‖ = 1

section
class Data where
  param : Parameters X
  face : Faces X param

variable [D : Data X]
local instance boxCells : CellStructure (Box X) := cells X D.param
local notation "P" => D.param

lemma within {n} (z : Disk n) : ‖z.val‖ < 1 ↔ z.val ∈ OpenDisk n := by
  simp only [OpenDisk, Metric.mem_ball, dist_zero_right]

lemma inside {n} (c : Layer X n) (z : Disk n) :
    ‖z.val‖ < 1 ↔ ∀ i, ‖(P n c z i).val‖ < 1 := by
  have h := D.face n c z
  simp only [rim, ← not_forall, not_iff_not] at h
  exact h

def parts {n} (c : Layer X n) (z : OpenDisk n) (i : ι) : OpenDisk (dim X c.val i) :=
  ⟨(P n c (interiorInclusion n z) i).val,
    (within (P n c (interiorInclusion n z) i)).mp ((inside X c (interiorInclusion n z)).mp
      ((within (interiorInclusion n z)).mpr z.property) i)⟩

lemma embedding (n) (c : Layer X n) : IsEmbedding (interiorMap (Box X) n c) := by
  have h : IsEmbedding (parts X c) := by
    have hc := (P n c).continuous.comp (interiorInclusion_embedding n).continuous
    exact IsEmbedding.of_comp
      (continuous_pi fun i => (continuous_subtype_val.comp
        ((continuous_apply i).comp hc)).subtype_mk _)
      (IsEmbedding.piMap (fun i => interiorInclusion_embedding (dim X c.val i))).continuous
      ((P n c).isEmbedding.comp (interiorInclusion_embedding n))
  apply IsEmbedding.of_comp
    ((characteristic (Box X) n c).continuous.comp (interiorInclusion_embedding n).continuous)
    forgetContinuous
  exact (IsEmbedding.piMap (fun i => CWStructure.interior_embedding _ (c.val i).2)).comp h

lemma cell_iff {n} (c : Layer X n) (x : Box X) :
    x ∈ openCell (Box X) n c ↔ ∀ i, forgetK x i ∈ openCell (X i) _ (c.val i).2 := by
  constructor
  · rintro ⟨z,rfl⟩ i
    exact ⟨parts X c z i,rfl⟩
  intro h
  choose y hy using h
  let t := fun i => interiorInclusion _ (y i)
  obtain ⟨z,hz⟩ := (P n c).surjective t
  have hz' : ‖z.val‖ < 1 := (inside X c z).mpr (by
    rw [hz]; exact fun i => (within (t i)).mpr (y i).property)
  refine ⟨⟨z.val,(within z).mp hz'⟩,forgetK.injective ?_⟩
  funext i
  change characteristic (X i) _ (c.val i).2 (P n c z i) = _
  rw [hz]
  exact hy i

def pack (c : Tuple X) : Σ n, Layer X n := ⟨_,⟨c,rfl⟩⟩

lemma covering : ⋃ n, ⋃ c, openCell (Box X) n c = univ := by
  apply eq_univ_of_forall
  intro x
  choose c hc using fun i => selectCell (forgetK x i)
  exact mem_iUnion₂.mpr ⟨_,(pack X c).2,(cell_iff X _ x).mpr hc⟩

lemma disj : (univ : Set (Σ n, Cell (Box X) n)).PairwiseDisjoint
    (fun c => openCell (Box X) c.1 c.2) := by
  rintro ⟨n,c⟩ _ ⟨m,d⟩ _ h
  apply disjoint_left.mpr
  intro x hx hy
  have he : (c : Layer X n).val = (d : Layer X m).val := by
    funext i
    exact CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) (forgetK x i)
      ((cell_iff X c x).mp hx i) ((cell_iff X d x).mp hy i)
  apply h
  change Layer X n at c
  change Layer X m at d
  rcases c with ⟨c,rfl⟩
  rcases d with ⟨d,rfl⟩
  cases he
  rfl

lemma factorDim {Y : Type u} [TopologicalSpace Y] [CWStructure Y] {n} (c : Cell Y n)
    (z : Disk n) : ∃ d : Σ m, Cell Y m, characteristic Y n c z ∈ openCell Y d.1 d.2 ∧
      d.1 ≤ n ∧ (‖z.val‖ = 1 → d.1 < n) := by
  by_cases h : ‖z.val‖ = 1
  · let y : Sphere n := ⟨z.val,by simpa only [Metric.mem_sphere, dist_zero_right] using h⟩
    have hy := CWStructure.boundary_lands n c (mem_univ y)
    obtain ⟨m,hm,d,hd⟩ := by simpa only [skeletonLT,mem_iUnion] using hy
    exact ⟨⟨m,d⟩,hd,hm.le,fun _ => hm⟩
  exact ⟨⟨n,c⟩,⟨⟨z.val,(within z).mp (not_not.mp (mt (rim z).mpr h))⟩,rfl⟩,
    le_rfl,fun a => (h a).elim⟩

lemma boundary (n) (c : Layer X n) :
    MapsTo (boundaryMap (Box X) n c) univ (skeletonLT (Box X) n) := by
  intro y _
  let z := boundaryInclusion n y
  have hz : ‖z.val‖ = 1 := by change ‖y.val‖ = 1; simpa only [Metric.mem_sphere,dist_zero_right] using y.property
  obtain ⟨i,hi⟩ := (D.face n c z).mp hz
  choose d hd hle hlt using fun j => factorDim (c.val j).2 (P n c z j)
  have h : ∑ j, dim X d j < n := calc
    _ < ∑ j, dim X c.val j := Finset.sum_lt_sum (fun j _ => hle j)
      ⟨i,Finset.mem_univ i,hlt i hi⟩
    _ = n := c.property
  exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨h,mem_iUnion.mpr
    ⟨(pack X d).2,(cell_iff X _ _).mpr hd⟩⟩⟩

lemma finiteCells (n) (c : Layer X n) : ∃ F : Finset (Σ m, Cell (Box X) m),
    closedCell (Box X) n c ⊆ ⋃ d ∈ F, openCell (Box X) d.1 d.2 := by
  classical
  choose F hF using fun i => CWStructure.closure_finite _ (c.val i).2
  have hf := Set.Finite.pi' (fun i => (F i).finite_toSet)
  refine ⟨(hf.image (pack X)).toFinset,?_⟩
  rintro _ ⟨z,rfl⟩
  choose d hd hx using fun i => mem_iUnion₂.mp (hF i ⟨P n c z i,rfl⟩)
  exact mem_iUnion₂.mpr ⟨pack X d,((hf.image (pack X)).mem_toFinset).mpr ⟨d,hd,rfl⟩,
    (cell_iff X _ _).mpr hx⟩

omit D in
lemma finiteSupport (A : ∀ i, Subcomplex (X i)) (ha : ∀ i, (A i).IsFinite) :
    {d : Tuple X | ∀ i, (d i).2 ∈ (A i).cells (d i).1}.Finite :=
  Set.Finite.pi' (t := fun i => {d : Σ n, Cell (X i) n | d.2 ∈ (A i).cells d.1}) ha

lemma weak (B : Set (Box X)) : IsClosed B ↔
    ∀ n (c : Cell (Box X) n), IsClosed (characteristic (Box X) n c ⁻¹' B) := by
  refine ⟨fun h n c => h.preimage (characteristic _ n c).continuous,fun h => ?_⟩
  apply UCompactlyGeneratedSpace.isClosed.{u}
  intro S f
  choose A ha hr using fun i => CWTopology.compactMap
    (show C(S,X i) from ⟨_,(continuous_apply i).comp (forgetContinuous.comp f.continuous)⟩)
  let T := {d : Tuple X | ∀ i, (d i).2 ∈ (A i).cells (d i).1}
  let L (d : Tuple X) := characteristic (Box X) _ (pack X d).2
  let R := ⋃ d ∈ T, L d '' (L d ⁻¹' B)
  have hc : IsClosed R := (finiteSupport X A ha).isClosed_biUnion fun d _ =>
    ((h _ (pack X d).2).isCompact.image (L d).continuous).isClosed
  suffices f ⁻¹' B = f ⁻¹' R by rw [this]; exact hc.preimage f.continuous
  ext s
  constructor
  · intro hs
    choose d hd using fun i => selectCell (forgetK (f s) i)
    have ht : d ∈ T := fun i => selected_of_openCell_mem (A i) _ (hd i) (hr i ⟨s,rfl⟩)
    obtain ⟨z,hz⟩ := (cell_iff X (pack X d).2 (f s)).mpr hd
    change L d (interiorInclusion _ z) = f s at hz
    exact mem_iUnion₂.mpr ⟨d,ht,_,show L d (interiorInclusion _ z) ∈ B from hz.symm ▸
      (show f s ∈ B from hs),hz⟩
  · intro hs
    obtain ⟨d,_,z,hz,he⟩ := mem_iUnion₂.mp (show f s ∈ R from hs)
    exact show f s ∈ B from he ▸ (show L d z ∈ B from hz)

@[instance_reducible] def boxCW : CWStructure (Box X) :=
  cwStructureOfWeak (embedding X) (disj X) (covering X) (boundary X)
    (finiteCells X) (weak X)

local instance : CWStructure (Box X) := boxCW X

lemma selection (R : Set (Box X)) (J : Set (Tuple X)) (hr : IsClosed R)
    (h : ∀ n (c : Layer X n) x, x ∈ openCell (Box X) n c → (x ∈ R ↔ c.val ∈ J)) :
    ∃ B : Subcomplex (Box X), B.carrier = R ∧ (J.Finite → B.IsFinite) := by
  let s := fun n => {c : Layer X n | c.val ∈ J}
  have he : (⋃ n, ⋃ c : s n, openCell (Box X) n c.val) = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hx
      exact (h n c.val x hc).mpr c.property
    intro hx
    have hm : x ∈ ⋃ n, ⋃ c, openCell (Box X) n c := by rw [covering X]; trivial
    obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hm
    exact mem_iUnion₂.mpr ⟨n,⟨c,(h n c x hc).mp hx⟩,hc⟩
  let B : Subcomplex (Box X) :=
    { cells := s
      contains_closures := by
        intro n c hc
        rw [he]
        exact closure_minimal (fun x hx => (h n c x hx).mpr hc) hr }
  refine ⟨B,he,fun hj => (hj.image (pack X)).subset ?_⟩
  rintro ⟨n,c⟩ hc
  change Layer X n at c
  rcases c with ⟨d,rfl⟩
  exact ⟨d,hc,rfl⟩

lemma selected (A : ∀ i, Subcomplex (X i)) (n) (c : Layer X n) (x : Box X)
    (hx : x ∈ openCell (Box X) n c) (i : ι) :
    forgetK x i ∈ (A i).carrier ↔ (c.val i).2 ∈ (A i).cells (c.val i).1 := by
  have hi := (cell_iff X c x).mp hx i
  exact ⟨selected_of_openCell_mem (A i) _ hi,
    fun ha => mem_iUnion₂.mpr ⟨_,⟨_,ha⟩,hi⟩⟩

lemma pairs (A : ∀ i, Subcomplex (X i)) :
    ∃ B E : Subcomplex (Box X),
      (∀ x, x ∈ B.carrier ↔ ∃ i, forgetK x i ∈ (A i).carrier) ∧
      (∀ x, x ∈ E.carrier ↔ ∀ i, forgetK x i ∈ (A i).carrier) ∧
      ((∀ i, (A i).IsFinite) → E.IsFinite) := by
  let R := fun i => {x : Box X | forgetK x i ∈ (A i).carrier}
  have hr : ∀ i, IsClosed (R i) := fun i =>
    (CWTopology.closed (A i)).preimage ((continuous_apply i).comp forgetContinuous)
  obtain ⟨B,hb,_⟩ := selection X (⋃ i, R i)
    {d | ∃ i, (d i).2 ∈ (A i).cells (d i).1} (isClosed_iUnion_of_finite hr)
    (fun n c x hx => mem_iUnion.trans (exists_congr (selected X A n c x hx)))
  obtain ⟨E,he,hf⟩ := selection X (⋂ i, R i)
    {d | ∀ i, (d i).2 ∈ (A i).cells (d i).1} (isClosed_iInter hr)
    (fun n c x hx => mem_iInter.trans (forall_congr' (selected X A n c x hx)))
  refine ⟨B,E,?_,?_,fun ha => hf (finiteSupport X A ha)⟩
  · rw [hb]; exact fun _ => mem_iUnion
  · rw [he]; exact fun _ => mem_iInter

end

theorem product : Spec.product.{u} := by
  intro ι _ X _ _ q hq order
  choose p hp using fun n (c : Layer X n) => splitDisk q hq _ n (order n c)
  let _ : Data X := ⟨p,fun n c => (hp n c).2⟩
  refine ⟨boxCW X,fun n => Equiv.refl (Layer X n),?_,?_,pairs X⟩
  · exact fun n c => ⟨p n c,hp n c,fun _ _ => rfl⟩
  · exact fun _ c => cell_iff X c

end JointTopology.Homotopy.HCells
