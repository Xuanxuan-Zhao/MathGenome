import Mathlib.Algebra.Category.ModuleCat.Ulift
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLocalDisks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover

noncomputable section
open Set CategoryTheory P202.Cellular P202Specs.RelativeSingularChains
open P202Specs.CellularChains (referenceDiskPair)
namespace JointTopology.Incidence
universe u v
variable {m n : ℕ} {P : Pair.{0}} {D : Family P m n} {s : Fin n → ℤ}

theorem Oriented.signed
    {o : (H.{u} m).obj (upPair P) ≃ₗ[ℤ] (H.{u} m).obj (referenceDiskPair m)}
    (hs : Oriented D s o) (Q : Pair.{u})
    (f : C(P.space,Q.space)) (a : Fin n → C(Disk m,Q.space))
    (G : C(P.space × unitInterval,Q.space))
    (start : ∀ x, G (x,0) = f x)
    (fixed : ∀ x ∈ P.subspace, ∀ t, G (x,t) = f x)
    (rest : ∀ x ∈ D.rest, G (x,1) ∈ Q.subspace)
    (onDisk : ∀ i z, G (D.param i z,1) = a i z) :
    Signed D s (Q := Q) f a := by
  refine ⟨o,hs,?_⟩
  obtain ⟨hi,hd,eq⟩ := hs
  have hf : MapsTo f P.subspace Q.subspace := by
    intro x hx
    rw [← fixed x hx 1]
    exact rest x (hi hx)
  have ha (i) (x : Disk m) (hx : ‖x.val‖ = 1) : a i x ∈ Q.subspace := by
    rw [← onDisk]
    exact rest _ (hd i x hx)
  refine ⟨hf,ha,?_⟩
  let R : Pair.{u} := upPair ⟨P.space,D.rest⟩
  let last : R ⟶ Q :=
    ⟨TopCat.ofHom ⟨fun x => G (x.down,1),
      G.continuous.comp (continuous_uliftDown.prodMk continuous_const)⟩,
      fun x hx => rest x.down hx⟩
  let inc : upPair P ⟶ R := ⟨𝟙 _,fun _ h => hi h⟩
  let b (i : Fin n) : referenceDiskPair m ⟶ R :=
    ⟨TopCat.ofHom ⟨fun x => ULift.up (D.param i x.down),
      continuous_uliftUp.comp ((D.param i).continuous.comp continuous_uliftDown)⟩,
      fun x hx => hd i x.down hx⟩
  let F := fromSmall (P := P) (Q := Q) f hf
  let h : P202Specs.PrismHomotopy.PairHomotopy F (inc ≫ last) :=
    { homotopy := {
        toFun := fun p => G (p.2.down,p.1)
        continuous_toFun := G.continuous.comp
          ((continuous_uliftDown.comp continuous_snd).prodMk continuous_fst)
        map_zero_left := fun x => start x.down
        map_one_left := fun _ => rfl }
      preserves := by
        intro t x
        change G (x.val.down,t) ∈ Q.subspace
        rw [fixed _ x.property]
        exact hf x.property }
  have hh : (H m).map F = (H m).map (inc ≫ last) :=
    (JointTopology.Singular.relativeHomology ℤ ℤ h m).1
  have hb (i) : b i ≫ last = fromDisk (Q := Q) (a i) (ha i) := by
    apply PairMap.ext
    ext x
    exact onDisk i x.down
  intro z
  have eqz := eq z
  change (H m).map inc z = ∑ i, s i • (H m).map (b i) (o z) at eqz
  change (H m).map F z = _
  rw [hh,Functor.map_comp,ModuleCat.comp_apply,eqz,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hb,Functor.map_comp,ModuleCat.comp_apply,map_zsmul]

/-- The two geometric inputs separate approximation from the source
fundamental-class calculation. The latter uses one sign list at both
universe levels so that the lift preserves the signs literally. -/
def Normalization : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
    (L : Subcomplex Y), (∀ k, ∀ c : Cell Y k, c ∉ L.cells k → k = m) →
  ∀ P : Pair.{0}, P = spherePair m ∨ P = P202Specs.SpheresDisks.diskPair m →
  ∀ f : C(P.space,Y), MapsTo f P.subspace L.carrier →
  ∃ (G : C(P.space × unitInterval,Y)) (n : ℕ) (D : Family P m n)
    (c : Fin n → Cell Y m),
    (∀ x, G (x,0) = f x) ∧ (∀ x ∈ P.subspace, ∀ t, G (x,t) = f x) ∧
    (∀ x ∈ D.rest, G (x,1) ∈ L.carrier) ∧
    (∀ i, c i ∉ L.cells m ∧ ∀ z, G (D.param i z,1) = characteristic Y m (c i) z)

def SourceSigns : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ P : Pair.{0},
    P = spherePair m ∨ P = P202Specs.SpheresDisks.diskPair m →
  ∀ (n : ℕ) (D : Family P m n), ∃ s : Fin n → ℤ,
    (∀ i, s i = 1 ∨ s i = -1) ∧ (∃ o, Oriented.{u} D s o) ∧ (∃ o, Oriented.{v} D s o)

theorem of_normalization (geom : Normalization.{u}) (signs : SourceSigns.{u,v}) :
    result.{u,v} := by
  intro m hm Y _ _ L dim P dom f hf
  obtain ⟨G,n,D,c,start,fixed,rest,cells⟩ := geom m hm Y L dim P dom f hf
  obtain ⟨s,unit,⟨o,orient⟩,⟨o',orient'⟩⟩ := signs m hm P dom n D
  refine ⟨G,n,D,c,s,start,fixed,rest,fun i => ⟨(cells i).1,unit i,(cells i).2⟩,
    orient.signed ⟨TopCat.of Y,L.carrier⟩ f (fun i => characteristic Y m (c i))
      G start fixed rest (fun i => (cells i).2),?_⟩
  intro E _ p hp g hg
  obtain ⟨K,⟨proj,init⟩,_⟩ := JointTopology.Homotopy.HCover.homotopyLifting
    E Y P.space p hp G g (fun x => (hg x).trans (start x).symm)
  let a (i : Fin n) : C(Disk m,E) :=
    ⟨fun z => K (D.param i z,1), K.continuous.comp
      ((D.param i).continuous.prodMk continuous_const)⟩
  have fixed' (x) (hx : x ∈ P.subspace) (t) : K (x,t) = g x := by
    let path : C(unitInterval,E) :=
      ⟨fun t => K (x,t), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
    exact (P202.Topology.constantLift E Y p hp (f x) path
      (fun r => (proj (x,r)).trans (fixed x hx r)) t).trans (init x)
  have rest' (x) (hx : x ∈ D.rest) : K (x,1) ∈ p ⁻¹' L.carrier := by
    rw [mem_preimage,proj]
    exact rest x hx
  exact ⟨K,a,proj,init,fixed',rest',fun i z =>
    ⟨rfl,(proj _).trans ((cells i).2 z)⟩,
    orient'.signed ⟨TopCat.of E,p ⁻¹' L.carrier⟩ g a K init fixed' rest' (fun _ _ => rfl)⟩

namespace Expansion
open Metric
abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Taper the translation off in the outer half of the disk. -/
def shift (q x : V m) := x - min 1 (2 * (1 - ‖x‖)) • q

theorem shift_small (q x : V m) (hx : ‖x‖ ≤ 1/2) : shift q x = x - q := by
  rw [shift,min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (1 - ‖x‖)),one_smul]

variable {q : V m} {r : ℝ}

theorem shift_large (small : ‖q‖ + r < 1/2) {x : V m}
    (hx : ‖x‖ ≤ 1) (outside : r ≤ ‖x - q‖) : r ≤ ‖shift q x‖ := by
  by_cases h : ‖x‖ ≤ 1/2
  · rwa [shift_small _ _ h]
  let t := min 1 (2 * (1 - ‖x‖))
  have ht : 0 ≤ t := le_min zero_le_one (by linarith)
  have b : ‖t • q‖ ≤ ‖q‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  change r ≤ ‖x - t • q‖
  exact le_trans (by linarith : r ≤ ‖x‖ - ‖t • q‖) (norm_sub_norm_le _ _)

def expand (q : V m) (r : ℝ) (hr : 0 < r) (x : Disk m) : Disk m :=
  ⟨(max r ‖shift q x.val‖)⁻¹ • shift q x.val, by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hr (le_max_left _ _)))]
    exact (inv_mul_le_iff₀ (lt_of_lt_of_le hr (le_max_left _ _))).mpr
      (by rw [mul_one]; exact le_max_right _ _)⟩

theorem continuous_expand (q : V m) (hr : 0 < r) : Continuous (expand q r hr) := by
  have hs : Continuous (fun x : Disk m => shift q x.val) := by
    unfold shift
    fun_prop
  exact (((continuous_const.max hs.norm).inv₀
    (fun _ => (lt_of_lt_of_le hr (le_max_left _ _)).ne')).smul hs).subtype_mk _

theorem expand_fixed (hr : 0 < r) (small : ‖q‖ + r < 1/2)
    (x : Disk m) (hx : ‖x.val‖ = 1) : expand q r hr x = x := by
  have h : r ≤ 1 := by linarith [norm_nonneg q]
  apply Subtype.ext
  simp [expand, shift, hx, max_eq_right h]

theorem expand_outer (hr : 0 < r) (small : ‖q‖ + r < 1/2)
    (x : Disk m) (hx : r ≤ ‖x.val - q‖) : ‖(expand q r hr x).val‖ = 1 := by
  have h := shift_large small (x := x.val)
    (by simpa only [mem_closedBall,dist_zero_right] using x.property) hx
  change ‖(max r ‖shift q x.val‖)⁻¹ • shift q x.val‖ = 1
  rw [norm_smul,Real.norm_eq_abs,max_eq_right h,abs_of_pos (inv_pos.mpr (hr.trans_le h)),
    inv_mul_cancel₀ (hr.trans_le h).ne']

theorem expand_inner (hr : 0 < r) (small : ‖q‖ + r < 1/2)
    (x : Disk m) (hx : ‖x.val - q‖ ≤ r) :
    (expand q r hr x).val = r⁻¹ • (x.val - q) := by
  have h : ‖x.val‖ ≤ 1/2 := by linarith [norm_sub_norm_le x.val q]
  simp only [expand, shift_small _ _ h, max_eq_left hx]

def deform (q : V m) (r : ℝ) (hr : 0 < r) : C(Disk m × unitInterval,Disk m) where
  toFun p := ⟨(1 - p.2.val) • p.1.val + p.2.val • (expand q r hr p.1).val,
    convex_closedBall _ _ p.1.property (expand q r hr p.1).property
      (sub_nonneg.mpr p.2.property.2) p.2.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    have hc := continuous_expand q hr
    apply Continuous.subtype_mk
    have ht : Continuous (fun x : Disk m × unitInterval => x.2.val) := continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub ht).smul (continuous_subtype_val.comp continuous_fst)).add
      (ht.smul (continuous_subtype_val.comp (hc.comp continuous_fst)))

theorem deform_zero (q : V m) (hr : 0 < r) (x : Disk m) : deform q r hr (x,0) = x := by
  apply Subtype.ext
  simp [deform]

theorem deform_one (q : V m) (hr : 0 < r) (x : Disk m) :
    deform q r hr (x,1) = expand q r hr x := by
  apply Subtype.ext
  simp [deform]

theorem deform_fixed (hr : 0 < r) (small : ‖q‖ + r < 1/2)
    (x : Disk m) (hx : ‖x.val‖ = 1) (t : unitInterval) : deform q r hr (x,t) = x := by
  apply Subtype.ext
  simp only [deform,ContinuousMap.coe_mk,expand_fixed hr small x hx,← add_smul,
    sub_add_cancel,one_smul]
end Expansion

open P202.Topology
open P202.Topology.HomotopyExtension
section Cells
variable {Y : Type u} [TopologicalSpace Y] [CWStructure Y]
variable (L : Subcomplex Y) (dim : ∀ k, ∀ c : Cell Y k, c ∉ L.cells k → k = m)

include dim in
theorem boundary_in (c : Cell Y m) (z : Disk m) (hz : ‖z.val‖ = 1) :
    characteristic Y m c z ∈ L.carrier := by
  let b : Sphere m := ⟨z.val, by simpa only [Metric.mem_sphere,dist_zero_right] using hz⟩
  have h : characteristic Y m c z ∈ skeletonLT Y m :=
    CWStructure.boundary_lands m c (mem_univ b)
  obtain ⟨k,hk,d,hd⟩ := by simpa only [skeletonLT,mem_iUnion] using h
  have hs : d ∈ L.cells k := by
    by_contra h'
    exact hk.ne (dim k d h')
  exact mem_iUnion₂.mpr ⟨k,⟨d,hs⟩,hd⟩

include dim in
theorem outside_cell (x : Y) (hx : x ∉ L.carrier) :
    ∃ c : Cell Y m, c ∉ L.cells m ∧ x ∈ openCell Y m c := by
  obtain ⟨k,c,h⟩ := mem_iUnion₂.mp (CWStructure.cover (X := Y) ▸
    (mem_univ x) : x ∈ ⋃ k, ⋃ c : Cell Y k, openCell Y k c)
  have hc : c ∉ L.cells k := fun h' => hx (mem_iUnion₂.mpr ⟨k,⟨c,h'⟩,h⟩)
  obtain rfl := dim k c hc
  exact ⟨c,hc,h⟩

include dim in
theorem glue (d : Cell Y m → C(Disk m × unitInterval,Disk m))
    (start : ∀ c z, d c (z,0) = z)
    (fix : ∀ c (z : Disk m), ‖z.val‖ = 1 → ∀ t, d c (z,t) = z) :
    ∃ G : C(Y × unitInterval,Y), (∀ x, G (x,0) = x) ∧
      (∀ x ∈ L.carrier, ∀ t, G (x,t) = x) ∧
      ∀ c : Cell Y m, c ∉ L.cells m → ∀ z t,
        G (characteristic Y m c z,t) = characteristic Y m c (d c (z,t)) := by
  classical
  have lift (x : Y) (t : unitInterval) : ∃ y : Y, (x ∈ L.carrier → y = x) ∧
      ∀ c : Cell Y m, c ∉ L.cells m → ∀ z : OpenDisk m, interiorMap Y m c z = x →
        y = characteristic Y m c (d c (interiorInclusion m z,t)) := by
    by_cases hx : x ∈ L.carrier
    · exact ⟨x,fun _ => rfl,fun c hc z hz =>
        (hc (selected_of_openCell_mem L c ⟨z,hz⟩ hx)).elim⟩
    obtain ⟨c,hc,z,hz⟩ := outside_cell L dim x hx
    refine ⟨characteristic Y m c (d c (interiorInclusion m z,t)),fun h => (hx h).elim,?_⟩
    intro b _ w hw
    have eq : (⟨m,c⟩ : Σ k, Cell Y k) = ⟨m,b⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x ⟨z,hz⟩ ⟨w,hw⟩
    cases eq
    cases (CWStructure.interior_embedding m c).injective (hz.trans hw.symm)
    rfl
  choose g hg hd using lift
  have cell (c : Cell Y m) (hc : c ∉ L.cells m) (z : Disk m) (t : unitInterval) :
      g (characteristic Y m c z) t = characteristic Y m c (d c (z,t)) := by
    have h : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
    rcases h.lt_or_eq with h|h
    · exact hd _ t c hc ⟨z.val, by simpa only [Metric.mem_ball,dist_zero_right] using h⟩ rfl
    rw [fix c z h t]
    exact hg _ t (boundary_in L dim c z h)
  refine ⟨⟨Function.uncurry g,?_⟩,?_,fun x hx t => hg x t hx,cell⟩
  · apply (homotopyContinuityTest _).mpr
    intro k c
    by_cases hc : c ∈ L.cells k
    · have eq : Function.uncurry g ∘ Prod.map (characteristic Y k c) (id : unitInterval → _) =
          characteristic Y k c ∘ Prod.fst := by
        funext p
        exact hg _ _ (selected_disk_mem closureOpenCell L c hc p.1)
      rw [eq]
      exact (characteristic Y k c).continuous.comp continuous_fst
    obtain rfl := dim k c hc
    have eq : Function.uncurry g ∘ Prod.map (characteristic Y k c) (id : unitInterval → _) =
        characteristic Y k c ∘ d c := funext fun p => cell c hc p.1 p.2
    rw [eq]
    exact (characteristic Y k c).continuous.comp (d c).continuous
  · intro x
    by_cases hx : x ∈ L.carrier
    · exact hg _ _ hx
    obtain ⟨c,hc,z,rfl⟩ := outside_cell L dim x hx
    change g (characteristic Y m c (interiorInclusion m z)) 0 = _
    rw [cell c hc,start]
    rfl
open Metric Topology JointTopology.CellApprox

theorem fresh_cell {c : Cell Y m} (hc : c ∉ L.cells m) :
    Disjoint (openCell Y m c) L.carrier :=
  disjoint_left.mpr fun _ h k => hc (selected_of_openCell_mem L c h k)

theorem cell_unique {c d : Cell Y m} {x : Y}
    (h : x ∈ openCell Y m c) (k : x ∈ openCell Y m d) : c = d := by
  have he : (⟨m,c⟩ : Σ i, Cell Y i) = ⟨m,d⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x h k
  cases he
  rfl

include dim in
theorem fresh_open {c : Cell Y m} (hc : c ∉ L.cells m) : IsOpen (openCell Y m c) := by
  rw [← isClosed_compl_iff,CWStructure.weak_topology]
  intro k b
  rw [preimage_compl,isClosed_compl_iff]
  by_cases hb : b ∈ L.cells k
  · have e : characteristic Y k b ⁻¹' openCell Y m c = ∅ := eq_empty_of_forall_notMem
      fun z h => disjoint_left.mp (fresh_cell L hc) h (selected_disk_mem closureOpenCell L b hb z)
    rw [e]
    exact isOpen_empty
  obtain rfl := dim k b hb
  have iff' (z : Disk k) : characteristic Y k b z ∈ openCell Y k c ↔
      ‖z.val‖ < 1 ∧ b = c := by
    constructor
    · intro h
      have hle : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using z.property
      have lt := hle.lt_of_ne fun he => disjoint_left.mp (fresh_cell L hc) h
        (boundary_in L dim b z he)
      exact ⟨lt,cell_unique (c := b) ⟨⟨z.val,by simpa only [mem_ball,dist_zero_right] using lt⟩,rfl⟩ h⟩
    rintro ⟨lt,rfl⟩
    exact ⟨⟨z.val,by simpa only [mem_ball,dist_zero_right] using lt⟩,rfl⟩
  have eq : characteristic Y k b ⁻¹' openCell Y k c =
      {z : Disk k | ‖z.val‖ < 1} ∩ { _z : Disk k | b = c } := Set.ext iff'
  rw [eq]
  exact (isOpen_lt continuous_subtype_val.norm continuous_const).inter isOpen_const

structure CellChart (Y : Type u) [TopologicalSpace Y] [CWStructure Y] (m : ℕ)
    (c : Cell Y m) where
  e : OpenPartialHomeomorph Y (Coord m)
  src : e.source = openCell Y m c
  tgt : e.target = ball 0 1
  coord : ∀ z : OpenDisk m, e (interiorMap Y m c z) = z.val

include dim in
theorem hasChart {c : Cell Y m} (hc : c ∉ L.cells m) : Nonempty (CellChart Y m c) := by
  let : Nonempty (OpenDisk m) := ⟨⟨0,mem_ball_self one_pos⟩⟩
  have emb : IsOpenEmbedding (interiorMap Y m c) :=
    ⟨CWStructure.interior_embedding m c,fresh_open L dim hc⟩
  let a := emb.toOpenPartialHomeomorph _
  let b := (isOpen_ball (x := (0 : Coord m)) (ε := 1)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  refine ⟨a.symm.trans b,?_,?_,?_⟩
  · simp [a,b,openCell]
  · rw [OpenPartialHomeomorph.trans_target]
    simp [a,b]
    ext x
    simp
  · intro z
    simp only [OpenPartialHomeomorph.trans_apply,a,b,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply,IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

def CellChart.chart {c : Cell Y m} (C : CellChart Y m c) : Chart Y :=
  let closed : ∀ r : ℝ, r < 1 → IsClosed (C.e.symm '' closedBall 0 r) :=
    fun r hr => ((isCompact_closedBall _ _).image_of_continuousOn
      (C.e.continuousOn_symm.mono (by rw [C.tgt]; exact closedBall_subset_ball hr))).isClosed
  ⟨m,C.e,0,1/4,1/2,3/4,by norm_num,by norm_num,by norm_num,
    by rw [C.tgt]; exact closedBall_subset_ball (by norm_num),
    closed _ (by norm_num),closed _ (by norm_num),closed _ (by norm_num)⟩

include dim in
theorem finite_charts {X : Type} [TopologicalSpace X] [CompactSpace X] (f : C(X,Y)) :
    ∃ S : Set (Cell Y m), S.Finite ∧ (∀ c ∈ S, c ∉ L.cells m) ∧
      (∀ x, f x ∉ L.carrier → ∃ c ∈ S, f x ∈ openCell Y m c) ∧
      Nonempty (∀ c : S, CellChart Y m c.val) := by
  obtain ⟨A,hA,hf⟩ := JointTopology.CWTopology.compactMap f
  let S := A.cells m \ L.cells m
  have hfin : (A.cells m).Finite := by
    let j : Cell Y m → Σ k, Cell Y k := Sigma.mk m
    have hj : Function.Injective j := by intro a b h; cases h; rfl
    exact Set.Finite.preimage (f := j) (s := {d : Σ k, Cell Y k | d.2 ∈ A.cells d.1}) hj.injOn hA
  refine ⟨S,hfin.sdiff,fun _ h => h.2,?_,⟨fun c => (hasChart L dim c.property.2).some⟩⟩
  intro x hx
  obtain ⟨c,hc,h⟩ := outside_cell L dim _ hx
  exact ⟨c,⟨selected_of_openCell_mem A c h (hf ⟨x,rfl⟩),hc⟩,h⟩
end Cells

open Metric Topology JointTopology.CellApprox
section Sheets
variable {Y : Type u} [TopologicalSpace Y] [CWStructure Y] {c : Cell Y m}
variable {X : Type} [TopologicalSpace X]

structure Sheets (f : X → Y) (C : CellChart Y m c) where
  q : Coord m
  r : ℝ
  pos : 0 < r
  small : ‖q‖ + r < 1/2
  I : Type
  fin : Finite I
  A : I → Set X
  cover : f ⁻¹' (C.e.symm '' closedBall q r) = ⋃ i, A i
  disj : Pairwise (fun i j => Disjoint (A i) (A j))
  closed : ∀ i, IsClosed (A i)
  bij : ∀ i, BijOn f (A i) (C.e.symm '' closedBall q r)

variable {C : CellChart Y m c} {f : X → Y}

theorem Sheets.target (B : Sheets f C) : closedBall B.q B.r ⊆ C.e.target := by
  rw [C.tgt]
  intro x hx
  rw [mem_ball,dist_zero_right]
  rw [mem_closedBall,dist_eq_norm] at hx
  linarith [norm_sub_norm_le x B.q,B.small]

theorem Sheets.open_piece (B : Sheets f C) (hf : Continuous f) (i : B.I) :
    IsOpen (B.A i ∩ f ⁻¹' (C.e.symm '' ball B.q B.r)) := by
  let U := f ⁻¹' (C.e.symm '' ball B.q B.r)
  have ho : IsOpen U := (C.e.symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans B.target)).preimage hf
  have cov : U ⊆ ⋃ j, B.A j := by
    rw [← B.cover]
    exact preimage_mono (image_mono ball_subset_closedBall)
  let : Finite B.I := B.fin
  have eq : B.A i ∩ U = U \ ⋃ j : {j // j ≠ i}, B.A j.val := by
    ext x
    constructor
    · rintro ⟨hi,hx⟩
      exact ⟨hx,fun he => by
        obtain ⟨j,hj⟩ := mem_iUnion.mp he
        exact disjoint_left.mp (B.disj j.property) hj hi⟩
    rintro ⟨hx,h⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cov hx)
    by_cases he : j = i
    · exact ⟨he ▸ hj,hx⟩
    exact (h (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)).elim
  rw [eq]
  exact ho.sdiff (isClosed_iUnion_of_finite (fun j => B.closed j.val))


def Sheets.point (B : Sheets f C) (z : Disk m) := B.r • z.val + B.q

theorem Sheets.point_mem (B : Sheets f C) (z : Disk m) :
    B.point z ∈ closedBall B.q B.r := by
  have hz : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using z.property
  rw [mem_closedBall,dist_eq_norm,point,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos B.pos]
  exact mul_le_of_le_one_right B.pos.le hz

theorem Sheets.point_onto (B : Sheets f C) {x : Coord m} (hx : x ∈ closedBall B.q B.r) :
    ∃ z : Disk m, B.point z = x ∧ (x ∈ ball B.q B.r → ‖z.val‖ < 1) := by
  rw [mem_closedBall,dist_eq_norm] at hx
  refine ⟨⟨B.r⁻¹ • (x - B.q),?_⟩,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr B.pos),inv_mul_le_iff₀ B.pos,mul_one]
    exact hx
  · simp [point,smul_inv_smul₀ B.pos.ne']
  · intro h
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr B.pos),
      inv_mul_lt_iff₀ B.pos,mul_one,mem_ball,dist_eq_norm] using h

variable [CompactSpace X] [T2Space X]

theorem Sheets.parametrize (B : Sheets f C) (hf : Continuous f) (i : B.I) :
    ∃ p : C(Disk m,X), IsEmbedding p ∧ range p = B.A i ∧
      range (p ∘ interiorInclusion m) = B.A i ∩ f ⁻¹' (C.e.symm '' ball B.q B.r) ∧
      ∀ z, f (p z) = C.e.symm (B.point z) := by
  let T := C.e.symm '' closedBall B.q B.r
  have : CompactSpace (B.A i) := isCompact_iff_compactSpace.mp (B.closed i).isCompact
  let e : B.A i ≃ T := (B.bij i).equiv f
  have he : Continuous e := (hf.comp continuous_subtype_val).subtype_mk _
  let a := he.homeoOfEquivCompactToT2
  let b : Disk m → T := fun z => ⟨_,B.point z,B.point_mem z,rfl⟩
  have hb : Continuous b := (C.e.continuousOn_symm.comp_continuous
    (show Continuous B.point by unfold point; fun_prop)
    (fun z => B.target (B.point_mem z))).subtype_mk _
  let p : C(Disk m,X) := ⟨fun z => (a.symm (b z)).val,
    continuous_subtype_val.comp (a.symm.continuous.comp hb)⟩
  have eq (z) : f (p z) = C.e.symm (B.point z) :=
    congrArg Subtype.val (a.apply_symm_apply (b z))
  have mem (z) : p z ∈ B.A i := (a.symm (b z)).property
  have inv (x) (hx : x ∈ B.A i) (z) (hz : C.e.symm (B.point z) = f x) : p z = x :=
    (B.bij i).injOn (mem z) hx ((eq z).trans hz)
  refine ⟨p,(p.continuous.isClosedEmbedding ?_).isEmbedding,?_,?_,eq⟩
  · intro z w h
    have heq := C.e.symm.injOn (B.target (B.point_mem z)) (B.target (B.point_mem w))
      (((eq z).symm.trans (congrArg f h)).trans (eq w))
    exact Subtype.ext (smul_right_injective (Coord m) B.pos.ne' (add_right_cancel heq))
  · refine Subset.antisymm (range_subset_iff.mpr mem) ?_
    intro x hx
    obtain ⟨y,hy,ey⟩ := (B.bij i).mapsTo hx
    obtain ⟨z,rfl,_⟩ := B.point_onto hy
    exact ⟨z,inv x hx z ey⟩
  · ext x
    constructor
    · rintro ⟨w,rfl⟩
      refine ⟨mem _,B.point (interiorInclusion m w),?_,(eq _).symm⟩
      have hw : ‖w.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using w.property
      rw [mem_ball,dist_eq_norm,point,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos B.pos]
      exact mul_lt_of_lt_one_right B.pos hw
    rintro ⟨hx,y,hy,ey⟩
    obtain ⟨z,rfl,hz⟩ := B.point_onto (ball_subset_closedBall hy)
    exact ⟨⟨z.val,by simpa only [mem_ball,dist_zero_right] using hz hy⟩,inv x hx z ey⟩

omit [CompactSpace X] [T2Space X] in
theorem Sheets.expand_point (B : Sheets f C) (z : Disk m) :
    ∃ w : OpenDisk m, C.e.symm (B.point z) = interiorMap Y m c w ∧
      Expansion.deform B.q B.r B.pos (interiorInclusion m w,1) = z := by
  let w : OpenDisk m := ⟨B.point z, by change B.point z ∈ ball 0 1; rw [← C.tgt]; exact B.target (B.point_mem z)⟩
  refine ⟨w,?_,?_⟩
  · have h : interiorMap Y m c w ∈ C.e.source := by rw [C.src]; exact ⟨w,rfl⟩
    exact (congrArg C.e.symm (C.coord w).symm).trans (C.e.left_inv h)
  rw [Expansion.deform_one]
  apply Subtype.ext
  have h : ‖(interiorInclusion m w).val - B.q‖ ≤ B.r := by
    change ‖B.point z - B.q‖ ≤ B.r
    simpa only [mem_closedBall,dist_eq_norm] using B.point_mem z
  rw [Expansion.expand_inner B.pos B.small _ h]
  change B.r⁻¹ • (B.r • z.val + B.q - B.q) = z.val
  rw [add_sub_cancel_right,inv_smul_smul₀ B.pos.ne']

end Sheets

section Assembly
variable {Y : Type u} [TopologicalSpace Y] [CWStructure Y]
variable (L : Subcomplex Y) (dim : ∀ k, ∀ c : Cell Y k, c ∉ L.cells k → k = m)

include dim in
theorem assemble [CompactSpace P.space] [T2Space P.space]
    (S : Set (Cell Y m)) [Finite S] (fresh : ∀ c ∈ S, c ∉ L.cells m)
    (C : ∀ c : S, CellChart Y m c.val)
    (f : C(P.space,Y)) (hf : MapsTo f P.subspace L.carrier)
    (hits : ∀ x, f x ∉ L.carrier → ∃ c : S, f x ∈ openCell Y m c.val)
    (B : ∀ c : S, Sheets f (C c)) :
    ∃ (G : C(P.space × unitInterval,Y)) (n : ℕ) (D : Family P m n)
      (c : Fin n → Cell Y m),
      (∀ x, G (x,0) = f x) ∧ (∀ x ∈ P.subspace, ∀ t, G (x,t) = f x) ∧
      (∀ x ∈ D.rest, G (x,1) ∈ L.carrier) ∧
      (∀ i, c i ∉ L.cells m ∧ ∀ z, G (D.param i z,1) = characteristic Y m (c i) z) := by
  classical
  let d (c : Cell Y m) : C(Disk m × unitInterval,Disk m) :=
    if h : c ∈ S then
      let b := B ⟨c,h⟩
      Expansion.deform b.q b.r b.pos
    else ⟨Prod.fst,continuous_fst⟩
  have dS (c : S) : d c.val = Expansion.deform (B c).q (B c).r (B c).pos := by
    simp only [d,dite_eq_left c.property]
  have start (c z) : d c (z,0) = z := by
    unfold d
    split
    · exact Expansion.deform_zero _ _ _
    rfl
  have fix (c) (z : Disk m) (hz : ‖z.val‖ = 1) (t) : d c (z,t) = z := by
    unfold d
    split
    · rename_i h
      exact Expansion.deform_fixed _ (B ⟨c,h⟩).small _ hz t
    rfl
  obtain ⟨g,g0,gL,gc⟩ := glue L dim d start fix
  let G : C(P.space × unitInterval,Y) :=
    ⟨fun p => g (f p.1,p.2),g.continuous.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  choose p emb ran op eq using fun (c : S) => (B c).parametrize f.continuous
  let J := Σ c : S, (B c).I
  let inst (c : S) : Finite (B c).I := (B c).fin
  let e := (Finite.equivFin J).symm
  have loc (c : S) (i : (B c).I) (x) (hx : x ∈ range (p c i)) :
      f x ∈ openCell Y m c.val := by
    rw [ran] at hx
    obtain ⟨y,hy,he⟩ := ((B c).bij i).mapsTo hx
    rw [← he,← (C c).src]
    exact (C c).e.map_target ((B c).target hy)
  have dis : Pairwise (fun i j : J => Disjoint (range (p i.1 i.2)) (range (p j.1 j.2))) := by
    rintro ⟨c,i⟩ ⟨b,j⟩ ne
    apply disjoint_left.mpr
    intro x hx hy
    have h : c = b := Subtype.ext (cell_unique (loc c i x hx) (loc b j x hy))
    subst b
    exact disjoint_left.mp ((B c).disj (show i ≠ j from fun he => ne (by cases he; rfl)))
      (ran c i ▸ hx) (ran c j ▸ hy)
  let D : Family P m (Nat.card J) := {
    param := fun i => p (e i).1 (e i).2
    embed := fun i => emb _ _
    disjoint := fun _ _ h => dis (e.injective.ne h)
    inside := fun i => disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp (fresh_cell L (fresh _ (e i).1.property)) (loc _ _ x hx) (hf hy)
    opened := fun i => by rw [op]; exact (B _).open_piece f.continuous _ }
  refine ⟨G,_,D,fun i => (e i).1.val,fun x => g0 _,fun x hx t => gL _ (hf hx) t,?_,?_⟩
  · intro x hx
    change g (f x,1) ∈ L.carrier
    by_cases h : f x ∈ L.carrier
    · rwa [gL _ h]
    obtain ⟨c,w,hw⟩ := hits x h
    rw [← hw]
    change g (characteristic Y m c.val (interiorInclusion m w),1) ∈ L.carrier
    rw [gc _ (fresh _ c.property),dS c,Expansion.deform_one]
    apply boundary_in L dim
    apply Expansion.expand_outer _ (B c).small
    by_contra! lt
    have mem : f x ∈ (C c).e.symm '' ball (B c).q (B c).r := by
      refine ⟨w.val,by rw [mem_ball,dist_eq_norm]; exact lt,?_⟩
      rw [← (C c).coord w,hw]
      exact (C c).e.left_inv (by rw [(C c).src]; exact ⟨w,hw⟩)
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((B c).cover ▸
      (show x ∈ f ⁻¹' ((C c).e.symm '' closedBall (B c).q (B c).r) from
        image_mono ball_subset_closedBall mem) : x ∈ ⋃ j, (B c).A j)
    apply hx
    obtain ⟨i,hi⟩ := e.surjective ⟨c,j⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    change x ∈ range (p (e i).1 (e i).2 ∘ interiorInclusion m)
    rw [hi]
    rw [op]
    exact ⟨hj,mem⟩
  · intro i
    let c := (e i).1
    refine ⟨fresh _ c.property,fun z => ?_⟩
    change g (f (p c (e i).2 z),1) = characteristic Y m c.val z
    obtain ⟨w,hw,he⟩ := (B c).expand_point z
    rw [eq,hw]
    change g (characteristic Y m c.val (interiorInclusion m w),1) = _
    rw [gc _ (fresh _ c.property),dS c,he]
end Assembly

open P202.Cellular.AbstractSimplicialComplex

namespace Triangulation

def skel (k m : ℕ) : AbstractSimplicialComplex (Fin (k+1)) where
  simplices := {s | s.Nonempty ∧ s.card ≤ m+1}
  nonempty _ h := h.1
  face h sub hn := ⟨hn,(Finset.card_le_card sub).trans h.2⟩

abbrev part (k m : ℕ) := {p : StandardSimplex k // p.weights.support.card ≤ m+1}

def realize (k m : ℕ) : (skel k m).Realization ≃ₜ part k m := by
  let K := skel k m
  have hK : K.IsFinite := Set.toFinite _
  let : T2Space (StandardSimplex k) := (finiteSimplexTopology (Fin (k+1))).t2Space
  let : CompactSpace K.Realization := ⟨finiteRealization_compact K hK⟩
  let e : K.Realization ≃ part k m :=
    ⟨fun p => ⟨p.val,p.property.2⟩,fun p =>
      ⟨p.val,Convexity.StdSimplex.support_weights_nonempty _,p.property⟩,fun _ => rfl,fun _ => rfl⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := e)
  apply continuous_def.mpr
  intro U hu
  apply (simplicialWeakTopology K _).mpr
  intro s
  exact hu.preimage (show Continuous (e ∘ K.simplexChart s) from
    (Convexity.StdSimplex.continuous_map ℝ (Subtype.val : s.val → Fin (k+1))).subtype_mk _)


theorem full (k : ℕ) (p : StandardSimplex k) :
    p.weights.support = Finset.univ ↔ p ∈ standardSimplexInterior k := by
  rw [Finset.eq_univ_iff_forall]
  apply forall_congr'
  intro i
  rw [Finsupp.mem_support_iff]
  exact ⟨fun h => (p.nonneg i).lt_of_ne h.symm,fun h => h.ne'⟩

theorem domain (m : ℕ) (P : Pair.{0})
    (dom : P = spherePair m ∨ P = P202Specs.SpheresDisks.diskPair m) :
    ∃ k, Nonempty ((skel k m).Realization ≃ₜ P.space) := by
  rcases dom with rfl|rfl
  · obtain ⟨e,he⟩ := diskSimplexParametrization (m+1)
    let A := {x : Disk (m+1) // ‖x.val‖ = 1}
    let a : A ≃ₜ Sphere (m+1) := {
      toFun := fun x => ⟨x.val.val,by simpa only [mem_sphere,dist_zero_right] using x.property⟩
      invFun := fun x => ⟨boundaryInclusion _ x,
        by simpa only [boundaryInclusion,mem_sphere,dist_zero_right] using x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by unfold A; fun_prop
      continuous_invFun := by unfold boundaryInclusion; fun_prop }
    have iff' (x : Disk (m+1)) : ‖x.val‖ = 1 ↔ (e x).weights.support.card ≤ m+1 := by
      have h := (e x).weights.support.card_lt_iff_ne_univ
      rw [Fintype.card_fin,Nat.lt_succ_iff,Ne,full,he] at h
      rw [h,not_lt]
      exact ⟨fun h => h.ge,fun h => le_antisymm
        (by simpa only [mem_closedBall,dist_zero_right] using x.property) h⟩
    let b : A ≃ₜ part (m+1) m := e.subtype iff'
    exact ⟨m+1,⟨((realize (m+1) m).trans b.symm).trans a⟩⟩
  · obtain ⟨e,_⟩ := diskSimplexParametrization m
    let a : part m m ≃ₜ StandardSimplex m := {
      toFun := Subtype.val
      invFun := fun x => ⟨x,by simpa using x.weights.support.card_le_univ⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := by fun_prop }
    exact ⟨m,⟨((realize m m).trans a).trans e.symm⟩⟩
end Triangulation

theorem transport_sheets {Y : Type u} [TopologicalSpace Y] [CWStructure Y]
    {c : Cell Y m} (C : CellChart Y m c)
    {W : Type} {K : AbstractSimplicialComplex W} {X : Type} [TopologicalSpace X]
    (a : K.Realization ≃ₜ X) (f : X → Y)
    (h : LocalDisks K C.chart (f ∘ a)) : Nonempty (Sheets f C) := by
  obtain ⟨q,r,T,hr,hlt,sub,fin,cov,dis,prop⟩ := h (1/4) (by norm_num)
  change Coord m at q
  change closedBall q r ⊆ ball (0 : Coord m) (1/4) at sub
  change r < 1/4 at hlt
  have small : ‖q‖ + r < 1/2 := by
    have hq := sub (mem_closedBall_self hr.le)
    rw [mem_ball,dist_zero_right] at hq
    linarith
  let U := C.e.symm '' closedBall q r
  let A := fun s => range (K.simplexChart s) ∩ (f ∘ a) ⁻¹' U
  change (f ∘ a) ⁻¹' U = ⋃ s ∈ T, A s at cov
  refine ⟨q,r,hr,small,T,fin,fun s => a.symm ⁻¹' A s.val,?_,?_,?_,?_⟩
  · ext x
    have he := Set.ext_iff.mp cov (a.symm x)
    simp only [mem_preimage,Function.comp_apply,a.apply_symm_apply,mem_iUnion] at he
    simpa only [mem_iUnion,mem_preimage,Subtype.exists] using he
  · intro i j hij
    exact Disjoint.preimage a.symm (dis i.property j.property (fun h => hij (Subtype.ext h)))
  · exact fun i => (prop i.val i.property).2.2.2.1.preimage a.symm.continuous
  · intro i
    have b : BijOn (f ∘ a) (A i.val) U := (prop i.val i.property).2.2.2.2
    have h : BijOn a (A i.val) (a.symm ⁻¹' A i.val) :=
      ⟨fun x hx => by simpa using hx,a.injective.injOn,fun x hx => ⟨_,hx,a.apply_symm_apply x⟩⟩
    exact ⟨fun x hx => by simpa only [Function.comp_apply,a.apply_symm_apply] using b.mapsTo hx,
      fun x hx y hy he => a.symm.injective (b.injOn hx hy (by simpa using he)),
      fun y hy => by obtain ⟨x,hx,he⟩ := b.surjOn hy; exact ⟨_,h.mapsTo hx,he⟩⟩

theorem normalization : Normalization.{u} := by
  classical
  intro m hm Y _ _ L dim P dom f hf
  obtain ⟨k,⟨a⟩⟩ := Triangulation.domain m P dom
  let K := Triangulation.skel k m
  have hK : K.IsFinite := Set.toFinite _
  let : CompactSpace K.Realization := ⟨finiteRealization_compact K hK⟩
  let : T2Space K.Realization := simplicialHausdorff K
  let : CompactSpace P.space := a.compactSpace
  let : T2Space P.space := a.symm.isEmbedding.t2Space
  obtain ⟨S,fin,fresh,hits,⟨C⟩⟩ := finite_charts L dim f
  let : Finite S := fin
  have pair : Pairwise (fun i j : S => Disjoint (C i).chart.e.source (C j).chart.e.source) := by
    intro i j hij
    change Disjoint (C i).e.source (C j).e.source
    rw [(C i).src,(C j).src]
    exact disjoint_left.mpr fun _ h k => hij (Subtype.ext (cell_unique h k))
  obtain ⟨G,l,hG,init,fixed,stays,_,⟨b,hb⟩,balls⟩ :=
    JointTopology.CellApprox.localDisks K hK m hm (fun s => s.property.2)
      (fun i => (C i).chart) (fun _ => rfl) pair (f ∘ a) (f.continuous.comp a.continuous)
  let g : C(P.space,Y) :=
    ⟨fun x => G (1,a.symm x),hG.comp (continuous_const.prodMk a.symm.continuous)⟩
  have old (x) (hx : f x ∈ L.carrier) (t) : G (t,a.symm x) = f x := by
    rw [fixed,Function.comp_apply,a.apply_symm_apply]
    intro i
    change (f ∘ a) (a.symm x) ∉ (C i).e.source
    rw [Function.comp_apply,a.apply_symm_apply,(C i).src]
    exact fun h => disjoint_left.mp (fresh_cell L (fresh _ i.property)) h hx
  have hit (x) (hx : g x ∉ L.carrier) : ∃ i : S, g x ∈ openCell Y m i.val := by
    have ht : f x ∉ L.carrier := by
      intro h
      apply hx
      change G (1,a.symm x) ∈ L.carrier
      rwa [old x h 1]
    obtain ⟨c,hc,h⟩ := hits x ht
    let i : S := ⟨c,hc⟩
    refine ⟨i,?_⟩
    rw [← (C i).src]
    apply stays i
    change (f ∘ a) (a.symm x) ∈ (C i).e.source
    rw [Function.comp_apply,a.apply_symm_apply,(C i).src]
    exact h
  have sheets (i : S) : Nonempty (Sheets g (C i)) := by
    apply transport_sheets (C i) (b.trans a) g
    have he : g ∘ (b.trans a) = fun x => G (1,K.iteratedSubdivisionMap l x) := by
      funext x
      change G (1,a.symm (a (b x))) = _
      rw [a.symm_apply_apply]
      exact congrArg (fun y => G (1,y)) (congrFun hb x)
    rw [he]
    exact balls i
  have hg : MapsTo g P.subspace L.carrier := by
    intro x hx
    change G (1,a.symm x) ∈ L.carrier
    rw [old _ (hf hx)]
    exact hf hx
  obtain ⟨J,n,D,c,j0,jfix,rest,cell⟩ :=
    assemble L dim S fresh C g hg hit (fun i => (sheets i).some)
  let A : f.Homotopy g := {
    toFun := fun p => G (p.1,a.symm p.2)
    continuous_toFun := hG.comp (continuous_fst.prodMk (a.symm.continuous.comp continuous_snd))
    map_zero_left := fun x => by simp [init]
    map_one_left := fun _ => rfl }
  let j : C(P.space,Y) := ⟨fun x => J (x,1),J.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let B : g.Homotopy j := {
    toFun := fun p => J (p.2,p.1)
    continuous_toFun := J.continuous.comp continuous_swap
    map_zero_left := j0
    map_one_left := fun _ => rfl }
  let F : C(P.space × unitInterval,Y) :=
    ⟨fun p => (A.trans B) (p.2,p.1),(A.trans B).continuous.comp continuous_swap⟩
  have endpt (x) : F (x,1) = J (x,1) := (A.trans B).map_one_left x
  refine ⟨F,n,D,c,(A.trans B).map_zero_left,?_,?_,?_⟩
  · intro x hx t
    change (A.trans B) (t,x) = f x
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact old x (hf hx) _
    · exact (jfix x hx _).trans (old x (hf hx) 1)
  · intro x hx
    rw [endpt]
    exact rest x hx
  · exact fun i => ⟨(cell i).1,fun z => (endpt _).trans ((cell i).2 z)⟩

namespace Raise
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory.Limits HomologicalComplex P202Specs.SingularChains
open P202.Homology.DiskBridge P202.Homology.CoefficientExtension
abbrev U := ModuleCat.uliftFunctor.{u,0} ℤ
abbrev V := U.{u}.mapHomologicalComplex (ComplexShape.down ℕ)

abbrev space (X : TopCat.{0}) := TopCat.of (ULift.{u} X)
def liftSpace (X : TopCat.{0}) : X ≃ₜ space.{u} X := Homeomorph.ulift.symm

def chainEquiv (X : TopCat.{0}) (n : ℕ) :
    ULift.{u} (Chains ℤ X n) ≃ₗ[ℤ] Chains ℤ (space.{u} X) n :=
  ULift.moduleEquiv.trans (Finsupp.mapDomain.linearEquiv ℤ ℤ (simplexTransport (liftSpace X) n))

def chainIso (X : TopCat.{0}) :
    V.{u}.obj (complex ℤ ℤ X) ≅ complex ℤ ℤ (space.{u} X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (chainEquiv X n).toModuleIso) (by
      intro i j hij
      have he : j+1 = i := hij
      subst i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨x⟩
      let e := fun n => Finsupp.mapDomain.linearEquiv ℤ ℤ (simplexTransport (liftSpace.{u} X) n)
      change boundary ℤ ℤ (space X) j (e (j+1) x) = e j (boundary ℤ ℤ X j x)
      induction x using Finsupp.induction_linear with
      | zero => rw [map_zero,map_zero,map_zero,map_zero]
      | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
      | single s a =>
        have single (n : ℕ) (t : Simplex X n) :
            e n (Finsupp.single t a) = Finsupp.single (simplexTransport (liftSpace X) n t) a := by
          simp [e,Finsupp.mapDomain.linearEquiv]
        rw [single,P202.SingularChains.boundary_single,P202.SingularChains.boundary_single,map_sum]
        simp only [map_zsmul,single,simplexTransport_face])

def liftMap {P Q : Pair.{0}} (f : P ⟶ Q) : upPair.{u} P ⟶ upPair.{u} Q :=
  ⟨TopCat.ofHom ⟨fun x => ULift.up (f.map x.down),
    continuous_uliftUp.comp (f.map.hom.continuous.comp continuous_uliftDown)⟩,
    fun _ h => f.mapsTo h⟩

theorem chainNat {X X' : TopCat.{0}} (f : X ⟶ X') (g : space.{u} X ⟶ space.{u} X')
    (h : ∀ x, ULift.up (f x) = g (ULift.up x)) :
    V.map (chainMap ℤ ℤ f) ≫ (chainIso X').hom =
      (chainIso X).hom ≫ chainMap ℤ ℤ g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  let e := fun Y : TopCat.{0} =>
    Finsupp.mapDomain.linearEquiv ℤ ℤ (simplexTransport (liftSpace.{u} Y) n)
  change e X' ((chainMap ℤ ℤ f).f n x) = (chainMap ℤ ℤ g).f n (e X x)
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single s a =>
    have single (Y : TopCat.{0}) (t : Simplex Y n) :
        e Y (Finsupp.single t a) = Finsupp.single (simplexTransport (liftSpace Y) n t) a := by
      simp [e,Finsupp.mapDomain.linearEquiv]
    rw [P202.SingularChains.chainMap_single,single,single,P202.SingularChains.chainMap_single,
      simplexTransport_natural (liftSpace X) (liftSpace X') f g h]

def subLift (P : Pair.{0}) : P.sub ≃ₜ (upPair.{u} P).sub where
  toFun x := ⟨ULift.up x.val,x.property⟩
  invFun x := ⟨x.val.down,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def absIso (X : TopCat.{0}) (Y : TopCat.{u}) (e : X ≃ₜ Y) :
    V.{u}.obj (complex ℤ ℤ X) ≅ complex ℤ ℤ Y :=
  chainIso X ≪≫ (chainFunctor ℤ ℤ).mapIso (TopCat.isoOfHomeo ((liftSpace X).symm.trans e))

def relIso (P : Pair.{0}) :
    V.{u}.obj (nonnegative ℤ ℤ P) ≅ nonnegative ℤ ℤ (upPair.{u} P) :=
  PreservesCokernel.iso V (inclusion (chainFunctor ℤ ℤ) P) ≪≫
    cokernel.mapIso _ _ (absIso _ _ (subLift P)) (chainIso P.space) (by
      dsimp only [absIso,Iso.trans_hom,Functor.mapIso_hom]
      rw [Category.assoc,← Functor.map_comp]
      exact chainNat P.inclusion _ (fun _ => rfl))

@[reassoc] theorem relIso_proj (P : Pair.{0}) :
    V.{u}.map (projection (chainFunctor ℤ ℤ) P) ≫ (relIso P).hom =
      (chainIso P.space).hom ≫ projection (chainFunctor ℤ ℤ) (upPair P) := by
  unfold relIso projection
  rw [Iso.trans_hom,← Category.assoc,PreservesCokernel.π_iso_hom,cokernel.mapIso_hom]
  exact cokernel.π_desc _ _ _

theorem relNat {P Q : Pair.{0}} (f : P ⟶ Q) :
    V.{u}.map (relativeMap (chainFunctor ℤ ℤ) f) ≫ (relIso Q).hom =
      (relIso P).hom ≫ relativeMap (chainFunctor ℤ ℤ) (liftMap f) := by
  apply (cancel_epi (V.{u}.map (projection (chainFunctor ℤ ℤ) P))).mp
  rw [← Category.assoc,← Functor.map_comp,projection_map,Functor.map_comp,
    Category.assoc,relIso_proj,relIso_proj_assoc,projection_map,← Category.assoc]
  exact congrArg (fun p => p ≫ projection (chainFunctor ℤ ℤ) (upPair Q))
    (chainNat f.map (liftMap f).map (fun _ => rfl))

def homIso (P : Pair.{0}) (m : ℕ) :
    U.{u}.obj ((H m).obj P) ≅ (H m).obj (upPair.{u} P) :=
  U.mapIso (ordinaryRelativeHomologyIso ℤ ℤ P m) ≪≫
  ((nonnegative ℤ ℤ P).sc m |>.mapHomologyIso U).symm ≪≫
  (HomologicalComplex.homologyFunctor _ _ m).mapIso (relIso P) ≪≫
  (ordinaryRelativeHomologyIso ℤ ℤ (upPair P) m).symm

theorem homNat {P Q : Pair.{0}} (f : P ⟶ Q) (m : ℕ) :
    U.{u}.map ((H m).map f) ≫ (homIso Q m).hom =
      (homIso P m).hom ≫ (H m).map (liftMap f) := by
  have h := ordinaryRelativeHomologyIso_natural ℤ ℤ f m
  have h' := ordinaryRelativeHomologyIso_natural ℤ ℤ (liftMap.{u} f) m
  have nat : U.{u}.map (homologyMap (relativeMap (chainFunctor ℤ ℤ) f) m) ≫
      ((nonnegative ℤ ℤ Q).sc m |>.mapHomologyIso U).inv =
      ((nonnegative ℤ ℤ P).sc m |>.mapHomologyIso U).inv ≫
        homologyMap (V.map (relativeMap (chainFunctor ℤ ℤ) f)) m :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((shortComplexFunctor _ _ m).map (relativeMap (chainFunctor ℤ ℤ) f)) U
  apply (cancel_mono (ordinaryRelativeHomologyIso ℤ ℤ (upPair.{u} Q) m).hom).mp
  simp only [homIso,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  change U.map (homologyMap _ (m : ℤ)) ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ homologyMap _ (m : ℤ) ≫ _
  erw [h',Iso.inv_hom_id_assoc,← Category.assoc,← Functor.map_comp,h,Functor.map_comp,
    Category.assoc,← Category.assoc (U.map _) _ (homologyMap _ _),nat,
    Category.assoc,← HomologicalComplex.homologyMap_comp,relNat,HomologicalComplex.homologyMap_comp]
  rfl

def equiv (P : Pair.{0}) (m : ℕ) :
    (H m).obj P ≃ₗ[ℤ] (H m).obj (upPair.{u} P) :=
  ULift.moduleEquiv.symm.trans (homIso P m).toLinearEquiv

theorem natural {P Q : Pair.{0}} (f : P ⟶ Q) (m : ℕ) (x : (H m).obj P) :
    equiv.{u} Q m ((H m).map f x) = (H m).map (liftMap f) (equiv P m x) :=
  congrArg (fun g => g (ULift.up x)) (homNat.{u} f m)

end Raise

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open P202Specs.LocalOrientation
open P202Specs.SpheresDisks (diskPair)
open P202Specs.SingularChains CategoryTheory.Limits HomologicalComplex

namespace Family
variable (D : Family P m n)
def relative : Pair := ⟨P.space,D.rest⟩

theorem sub : P.subspace ⊆ D.rest := by
  intro x hx h
  obtain ⟨i,z,rfl⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (D.inside i) ⟨_,rfl⟩ hx

theorem bd (i) (x : Disk m) (hx : ‖x.val‖ = 1) : D.param i x ∈ D.rest := by
  intro h
  obtain ⟨j,z,hz⟩ := mem_iUnion.mp h
  by_cases e : i = j
  · subst j
    have he : interiorInclusion m z = x := (D.embed i).injective hz
    subst x
    have hlt : ‖z.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using z.property
    exact hlt.ne hx
  exact disjoint_left.mp (D.disjoint e) ⟨x,rfl⟩ ⟨_,hz⟩

def inc : P ⟶ D.relative := ⟨𝟙 _,D.sub⟩
def piece (i : Fin n) : diskPair m ⟶ D.relative :=
  ⟨TopCat.ofHom (D.param i),fun x hx => D.bd i x hx⟩

theorem raiseSigns (s : Fin n → ℤ) (o : (H m).obj P ≃ₗ[ℤ] (H m).obj (diskPair m))
    (hs : ∀ x : (H m).obj P, (H m).map D.inc x =
      ∑ i, s i • (H m).map (D.piece i) (o x)) :
    ∃ e, Oriented.{u} D s e := by
  let a := Raise.equiv.{u} P m
  let b := Raise.equiv.{u} (diskPair m) m
  refine ⟨a.symm.trans (o.trans b),fun _ h => D.sub h,D.bd,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := a.surjective z
  change (H m).map (Raise.liftMap D.inc) (a x) =
    ∑ i, s i • (H m).map (Raise.liftMap (D.piece i)) (b (o (a.symm (a x))))
  rw [a.symm_apply_apply]
  have ht := congrArg (Raise.equiv.{u} D.relative m) (hs x)
  simpa only [map_sum,map_zsmul,Raise.natural] using ht
end Family


namespace Local
open P202.LocalOrientation

def atPoint {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (hf : IsEmbedding f) (x : X) :
    localPair X x ⟶ localPair Y (f x) :=
  ⟨TopCat.ofHom f,fun _ h => hf.injective.ne h⟩

theorem atPoint_iso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (f : C(X,Y)) (hf : IsEmbedding f) (x : X)
    (U : Set X) (ho : IsOpen U) (hx : x ∈ U) (himg : IsOpen (f '' U)) (m : ℕ) :
    IsIso ((H m).map (atPoint f hf x)) := by
  let z : U := ⟨x,hx⟩
  let e : U ≃ₜ (f '' U) := hf.homeomorphImage U
  let a := P202.LocalOrientation.openLocalInclusion U z
  let b := P202.LocalOrientation.openLocalInclusion (f '' U) (e z)
  have ha : IsIso ((H m).map a) := openLocalInclusion_isIso ℤ U ho z m
  have hb : IsIso ((H m).map b) := openLocalInclusion_isIso ℤ _ himg _ m
  have sq : a ≫ atPoint f hf x = (localPairIsoOfHomeomorph e z).hom ≫ b :=
    PairMap.ext _ _ rfl
  have h : IsIso ((H m).map a ≫ (H m).map (atPoint f hf x)) := by
    rw [← Functor.map_comp,sq,Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left ((H m).map a) _

def restrict (P : Pair.{0}) (x : P.space) (hx : x ∉ P.subspace) :
    P ⟶ localPair P.space x :=
  ⟨𝟙 _,fun y h he => hx (by change y = x at he; rwa [← he])⟩

def inner (m : ℕ) : Set (Disk m) := {z | ‖z.val‖ < 1}

theorem inner_eq (m : ℕ) : inner m = range (interiorInclusion m) := by
  ext z
  constructor
  · exact fun h => ⟨⟨z.val,by rw [mem_ball,dist_zero_right]; exact h⟩,rfl⟩
  rintro ⟨w,rfl⟩
  exact (show ‖w.val‖ < 1 by simpa only [mem_ball,dist_zero_right] using w.property)

theorem inner_open (m : ℕ) : IsOpen (inner m) :=
  isOpen_lt continuous_subtype_val.norm continuous_const

theorem disk_iso (x : (diskPair m).space) (hx : x ∉ (diskPair m).subspace) :
    IsIso ((H m).map (restrict (diskPair m) x hx)) := by
  have hlt : ‖x.val‖ < 1 := lt_of_le_of_ne
    (by simpa only [mem_closedBall,dist_zero_right] using x.property) hx
  let f : C(Disk m,Coord m) := ⟨Subtype.val,continuous_subtype_val⟩
  have he : IsEmbedding f := IsEmbedding.subtypeVal
  have ho : IsOpen (f '' inner m) := by
    have eq : f '' inner m = ball 0 1 := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        rw [mem_ball,dist_zero_right]
        exact hz
      exact fun h => ⟨⟨y,ball_subset_closedBall h⟩,
        (by rw [mem_ball,dist_zero_right] at h; exact h),rfl⟩
    rw [eq]
    exact isOpen_ball
  have hi := atPoint_iso f he x _ (inner_open m) hlt ho m
  have hi' : IsIso ((H m).map (restrict (diskPair m) x hx) ≫ (H m).map (atPoint f he x)) := by
    rw [← Functor.map_comp]
    exact P202.RelativeFundamentalClass.Disk.toLocalAt_isIso (Coord m) ℤ x.val hlt m
  exact IsIso.of_isIso_comp_right _ ((H m).map (atPoint f he x))


theorem projection_iso (P : Pair.{0}) [ContractibleSpace P.sub] (hm : 1 ≤ m) :
    IsIso (homologyMap (projection (ordinaryFunctor ℤ ℤ) P) (m : ℤ)) := by
  let S := sequence (ordinaryFunctor ℤ ℤ) P
  have hS := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (P202.RelativeSingularChains.sequence_shortExact (ordinaryFunctor ℤ ℤ) P)
  obtain ⟨x,⟨h⟩⟩ := (contractible_iff_id_nullhomotopic P.sub).mp inferInstance
  let r : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ x)
  have mono (j : ℤ) : Mono (homologyMap S.f j) := by
    let F := P202Specs.SingularChains.homologyFunctor ℤ ℤ j
    have eq : F.map P.inclusion ≫ F.map r = 𝟙 _ := by
      rw [← Functor.map_comp,← F.map_id]
      exact (P202.PrismHomotopy.homology ℤ ℤ (f := 𝟙 P.sub) (g := P.inclusion ≫ r) h j).1.symm
    change Mono (F.map P.inclusion)
    exact mono_of_mono_fac eq
  have hz : IsZero (S.X₁.homology (m : ℤ)) :=
    (P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ P.sub m hm).isZero_iff.mp
      (P202.PrismHomotopy.contractible ℤ ℤ P.sub _)
  have hmono : Mono (homologyMap S.g (m : ℤ)) :=
    (hS.homology_exact₂ _).mono_g (hz.eq_of_src _ _)
  have hepi : Epi (homologyMap S.g (m : ℤ)) := by
    have rel : (ComplexShape.down ℤ).Rel (m : ℤ) ((m : ℤ)-1) := by simp
    exact (hS.homology_exact₃ _ _ rel).epi_f
      ((hS.homology_exact₁ _ _ rel).mono_g_iff.mp (mono _))
  exact Balanced.isIso_of_mono_of_epi (homologyMap S.g (m : ℤ))

theorem sphere_iso (x : (spherePair m).space) (hx : x ∉ (spherePair m).subspace)
    (hm : 1 ≤ m) : IsIso ((H m).map (restrict (spherePair m) x hx)) := by
  let Q := localPair (spherePair m).space x
  let e := (SmoothManifolds.SphereCohomology.metricSphereHomeomorph m).symm
  let a : Q.sub ≃ₜ EuclideanSpace ℝ (Fin m) :=
    (e.subtype (fun y => (show y ≠ x ↔ e y ≠ e x from e.injective.ne_iff.symm))).trans
      (SmoothManifolds.SphereCohomology.PoleTopology.puncturedHomeomorph m (e x))
  let : ContractibleSpace Q.sub := a.contractibleSpace
  let : IsEmpty (spherePair m).sub := ⟨fun z => z.property⟩
  let F := ordinaryFunctor ℤ ℤ
  let p := projection F (spherePair m)
  let f := restrict (spherePair m) x hx
  have hp : IsIso p := P202.Homology.emptySubspace_projection_isIso ℤ ℤ _
  have hi : IsIso (homologyMap p (m : ℤ)) := by infer_instance
  have hc : IsIso (homologyMap p (m : ℤ) ≫ (H m).map f) := by
    change IsIso (homologyMap (projection F (spherePair m)) (m : ℤ) ≫
      homologyMap (relativeMap F f) (m : ℤ))
    rw [← HomologicalComplex.homologyMap_comp,projection_map]
    change IsIso (homologyMap (F.map (𝟙 _) ≫ projection F Q) (m : ℤ))
    rw [F.map_id,Category.id_comp]
    exact projection_iso Q hm
  exact IsIso.of_isIso_comp_left (homologyMap p (m : ℤ)) _

theorem source_iso (dom : P = spherePair m ∨ P = diskPair m) (hm : 1 ≤ m)
    (x : P.space) (hx : x ∉ P.subspace) : IsIso ((H m).map (restrict P x hx)) := by
  rcases dom with rfl|rfl
  · exact sphere_iso x hx hm
  exact disk_iso x hx

theorem finite_detection {X : Type} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : K.Finite) (m : ℕ) (a b : (H m).obj (supportedPair X K))
    (eq : ∀ x (hx : x ∈ K), (H m).map (pointMap hx) a = (H m).map (pointMap hx) b) :
    a = b := by
  classical
  induction K, hK using Set.Finite.induction_on with
  | empty =>
    exact (ModuleCat.isZero_iff_subsingleton.mp
      (P202.CompactOrientation.emptySupport_isZero (M := X) ℤ m)).elim _ _
  | @insert x K hx fin ih =>
    have hz : IsZero (SupportedGroup ℤ X ({x} ∩ K) (m+1)) := by
      rw [Set.disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hx)]
      exact P202.CompactOrientation.emptySupport_isZero ℤ _
    apply (P202.CompactOrientation.supportGluing ℤ {x} K isCompact_singleton fin.isCompact).1
      m hz a b
    · exact eq x (mem_insert _ _)
    apply ih
    intro y hy
    change (H m).map (pointMap hy) ((H m).map (supportMap (show K ⊆ insert x K from
      subset_insert _ _)) a) = (H m).map (pointMap hy) ((H m).map (supportMap
        (show K ⊆ insert x K from subset_insert _ _)) b)
    rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,
      P202.LocalOrientation.supportMap_pointMap]
    exact eq y _
end Local


namespace Family

def origin (m : ℕ) : Disk m := ⟨0,mem_closedBall_self one_pos.le⟩

abbrev Deleted (m : ℕ) := {x : Disk m // x ≠ origin m}

def radius (z : Deleted m) (t : unitInterval) := max (1-t.val) ‖z.val.val‖

theorem norm_pos (z : Deleted m) : 0 < ‖z.val.val‖ :=
  norm_pos_iff.mpr fun h => z.property (Subtype.ext h)

theorem rad_pos (z : Deleted m) (t) : 0 < radius z t :=
  (norm_pos z).trans_le (le_max_right _ _)

def push (z : Deleted m) (t : unitInterval) : Disk m :=
  ⟨(radius z t)⁻¹ • z.val.val,by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (rad_pos z t)),inv_mul_le_iff₀ (rad_pos z t),mul_one]
    exact le_max_right _ _⟩

theorem push_ne (z : Deleted m) (t) : push z t ≠ origin m := by
  intro h
  have he : (radius z t)⁻¹ • z.val.val = 0 := congrArg Subtype.val h
  exact smul_ne_zero (inv_ne_zero (rad_pos z t).ne') (norm_pos_iff.mp (norm_pos z)) he

theorem push_cont : Continuous (fun p : Deleted m × unitInterval => push p.1 p.2) := by
  have h : Continuous (fun p : Deleted m × unitInterval => radius p.1 p.2) := by
    unfold radius
    fun_prop
  exact ((h.inv₀ fun p => (rad_pos _ _).ne').smul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _

theorem push_zero (z : Deleted m) : push z 0 = z.val := by
  have h : ‖z.val.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using z.val.property
  apply Subtype.ext
  simp [push,radius,max_eq_left h]

theorem push_one (z : Deleted m) : ‖(push z 1).val‖ = 1 := by
  change ‖(radius z 1)⁻¹ • z.val.val‖ = 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (rad_pos z 1))]
  have h : radius z 1 = ‖z.val.val‖ := by simp [radius]
  rw [h,inv_mul_cancel₀ (norm_pos z).ne']

theorem push_fixed (z : Deleted m) (hz : ‖z.val.val‖ = 1) (t) : push z t = z.val := by
  have h : radius z t = 1 := by
    rw [radius,hz,max_eq_right (sub_le_self _ t.property.1)]
  apply Subtype.ext
  simp [push,h]

variable (D : Family P m n)
def center (i : Fin n) := D.param i (origin m)
def punctures := (range D.center)ᶜ

theorem rest_sub : D.rest ⊆ D.punctures := by
  intro x hx h
  obtain ⟨i,rfl⟩ := h
  exact hx (mem_iUnion.mpr ⟨i,⟨0,mem_ball_self one_pos⟩,rfl⟩)

theorem deleted_iff (i) (z : Disk m) : D.param i z ∈ D.punctures ↔ z ≠ origin m := by
  constructor
  · rintro h rfl
    exact h ⟨i,rfl⟩
  rintro h ⟨j,hj⟩
  by_cases eq : j = i
  · subst j
    exact h ((D.embed i).injective hj.symm)
  exact disjoint_left.mp (D.disjoint eq) ⟨_,hj⟩ ⟨z,rfl⟩

theorem rest_norm (i) (z : Disk m) (h : D.param i z ∈ D.rest) : ‖z.val‖ = 1 := by
  have hle : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using z.property
  refine hle.eq_or_lt.resolve_right fun lt => h (mem_iUnion.mpr ⟨i,⟨z.val,?_⟩,rfl⟩)
  simpa only [mem_ball,dist_zero_right] using lt

theorem retract [T2Space P.space] : StrongDeformationRetracts D.rest D.punctures := by
  classical
  have existsG (x : D.punctures) (t : unitInterval) :
      ∃ y : D.punctures, (x.val ∈ D.rest → y = x) ∧
      ∀ i (z : Deleted m), D.param i z.val = x.val → y.val = D.param i (push z t) := by
    by_cases hx : x.val ∈ D.rest
    · refine ⟨x,fun _ => rfl,?_⟩
      intro i z hz
      rw [push_fixed z (D.rest_norm _ _ (hz.symm ▸ hx)),hz]
    obtain ⟨i,w,hw⟩ := mem_iUnion.mp (not_not.mp hx)
    let z : Deleted m := ⟨interiorInclusion m w,(D.deleted_iff i _).mp
      (show D.param i (interiorInclusion m w) ∈ D.punctures by
        rw [show D.param i (interiorInclusion m w) = x.val from hw]; exact x.property)⟩
    have hz : D.param i z.val = x.val := hw
    refine ⟨⟨_,(D.deleted_iff i _).mpr (push_ne z t)⟩,fun h => (hx h).elim,?_⟩
    intro j u hu
    have e : i = j := by
      by_contra ne
      exact disjoint_left.mp (D.disjoint ne) ⟨_,hz⟩ ⟨_,hu⟩
    subst j
    have eu : z = u := Subtype.ext ((D.embed i).injective (hz.trans hu.symm))
    exact congrArg (fun a => D.param i (push a t)) eu
  choose g fix act using existsG
  have casesX (x : D.punctures) : x.val ∈ D.rest ∨ ∃ (i : Fin n) (z : Deleted m), D.param i z.val = x.val := by
    by_cases h : x.val ∈ D.rest
    · exact Or.inl h
    obtain ⟨i,w,hw⟩ := mem_iUnion.mp (not_not.mp h)
    have he : D.param i (interiorInclusion m w) = x.val := hw
    exact Or.inr ⟨i,⟨_,(D.deleted_iff i _).mp (he.symm ▸ x.property)⟩,he⟩
  refine ⟨D.rest_sub,⟨Function.uncurry g,?_⟩,?_,?_,fix⟩
  · let W := D.punctures × unitInterval
    let v : W → P.space := fun p => p.1.val
    have cv : Continuous v := continuous_subtype_val.comp continuous_fst
    let F : Option (Fin n) → Set W
      | none => v ⁻¹' D.rest
      | some i => v ⁻¹' range (D.param i)
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply (locallyFinite_of_finite F).continuous
    · apply eq_univ_of_forall
      intro p
      rcases casesX p.1 with h|⟨i,z,hz⟩
      · exact mem_iUnion.mpr ⟨none,h⟩
      exact mem_iUnion.mpr ⟨some i,z.val,hz⟩
    · rintro (_|i)
      · exact (isOpen_iUnion D.opened).isClosed_compl.preimage cv
      exact (isCompact_range (D.param i).continuous).isClosed.preimage cv
    · rintro (_|i)
      · exact cv.continuousOn.congr fun p hp => congrArg Subtype.val (fix p.1 p.2 hp)
      rw [continuousOn_iff_continuous_domRestrict]
      let T := F (some i)
      let e := (D.embed i).toHomeomorph
      let b : T → range (D.param i) := fun p => ⟨v p.val,p.property⟩
      have cb : Continuous b := (cv.comp continuous_subtype_val).subtype_mk _
      have eq (p : T) : D.param i (e.symm (b p)) = p.val.1.val :=
        congrArg Subtype.val (e.apply_symm_apply (b p))
      let z : T → Deleted m := fun p => ⟨e.symm (b p),(D.deleted_iff i _).mp
        (by rw [eq]; exact p.val.1.property)⟩
      have cz : Continuous z := (e.symm.continuous.comp cb).subtype_mk _
      have cont := (D.param i).continuous.comp
        (push_cont.comp (cz.prodMk (continuous_snd.comp continuous_subtype_val)))
      exact cont.congr fun p => (act _ _ i (z p) (eq p)).symm
  · intro x
    rcases casesX x with h|⟨i,z,hz⟩
    · exact fix _ _ h
    exact Subtype.ext ((act x 0 i z hz).trans (by rw [push_zero,hz]))
  · intro x
    change (g x 1).val ∈ D.rest
    rcases casesX x with h|⟨i,z,hz⟩
    · rwa [fix _ _ h]
    rw [act x 1 i z hz]
    exact D.bd i _ (push_one z)

def localize (i : Fin n) : D.relative ⟶ localPair P.space (D.center i) :=
  ⟨𝟙 _,fun _ h he => D.rest_sub h ⟨i,he.symm⟩⟩

theorem detect [T2Space P.space] (a b : (H m).obj D.relative)
    (h : ∀ i, (H m).map (D.localize i) a = (H m).map (D.localize i) b) : a = b := by
  let f : D.relative ⟶ supportedPair P.space (range D.center) := ⟨𝟙 _,D.rest_sub⟩
  have iso : IsIso ((H m).map f) :=
    P202.Homology.CellLocalization.enlargement_isIso ℤ ℤ D.relative D.punctures D.retract m
  apply (asIso ((H m).map f)).toLinearEquiv.injective
  apply Local.finite_detection (finite_range D.center) m
  rintro _ ⟨i,rfl⟩
  change (H m).map (pointMap (mem_range_self (f := D.center) i)) ((H m).map f a) =
    (H m).map (pointMap (mem_range_self (f := D.center) i)) ((H m).map f b)
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp]
  exact h i


theorem piece_iso [T2Space P.space] (i : Fin n) :
    IsIso ((H m).map (D.piece i ≫ D.localize i)) := by
  have hx : origin m ∉ (diskPair m).subspace := by
    change ¬ ‖(origin m).val‖ = 1
    simp [origin]
  have ho : IsOpen (D.param i '' Local.inner m) := by
    rw [Local.inner_eq,← range_comp]
    exact D.opened i
  let f := Local.restrict (diskPair m) (origin m) hx
  let g := Local.atPoint (D.param i) (D.embed i) (origin m)
  have hf : IsIso ((H m).map f) := Local.disk_iso _ hx
  have hg : IsIso ((H m).map g) := Local.atPoint_iso _ _ _ _ (Local.inner_open m)
    (by change ‖(origin m).val‖ < 1; simp [origin]) ho m
  have eq : D.piece i ≫ D.localize i = f ≫ g := PairMap.ext _ _ rfl
  rw [eq,Functor.map_comp]
  infer_instance

theorem off_diagonal {i j : Fin n} (hne : j ≠ i) :
    (H m).map (D.piece j ≫ D.localize i) = 0 := by
  let Q := supportedPair (Disk m) ∅
  let a : diskPair m ⟶ Q := ⟨𝟙 _,fun _ _ => notMem_empty _⟩
  let b : Q ⟶ localPair P.space (D.center i) :=
    ⟨TopCat.ofHom (D.param j),fun x _ h =>
      disjoint_left.mp (D.disjoint hne) ⟨x,h⟩ ⟨origin m,rfl⟩⟩
  have hz : IsZero ((H m).obj Q) := P202.CompactOrientation.emptySupport_isZero ℤ m
  have eq : D.piece j ≫ D.localize i = a ≫ b := PairMap.ext _ _ rfl
  rw [eq,Functor.map_comp,hz.eq_of_tgt ((H m).map a) 0,zero_comp]

theorem sign_change {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (a : A ≃ₗ[ℤ] ℤ) (f g : A ≃ₗ[ℤ] B) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, f x = s • g x := by
  let e := (a.symm.trans (f.trans g.symm)).trans a
  have eq (x : ℤ) : e x = x * e 1 := by
    simpa only [smul_eq_mul,mul_one] using e.map_smul x 1
  have hu : IsUnit (e 1) := by
    apply isUnit_of_dvd_one
    exact ⟨e.symm 1,by rw [mul_comm,← eq,e.apply_symm_apply]⟩
  refine ⟨e 1,Int.isUnit_iff.mp hu,fun x => ?_⟩
  apply g.symm.injective
  rw [map_zsmul,g.symm_apply_apply]
  apply a.injective
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm,← eq]
  simp [e]

theorem rank_disk (m : ℕ) : Nonempty ((H m).obj (diskPair m) ≃ₗ[ℤ] ℤ) :=
  (P202.SpheresDisks.diskHomology ℤ ℤ m m).1 rfl

theorem rank_source (hm : 1 ≤ m) (dom : P = spherePair m ∨ P = diskPair m) :
    Nonempty ((H m).obj P ≃ₗ[ℤ] ℤ) := by
  rcases dom with rfl|rfl
  · let : IsEmpty (spherePair m).sub := ⟨fun z => z.property⟩
    let p := projection (ordinaryFunctor ℤ ℤ) (spherePair m)
    have hp : IsIso p := P202.Homology.emptySubspace_projection_isIso ℤ ℤ _
    obtain ⟨e⟩ := (P202.SpheresDisks.sphereHomology ℤ ℤ m m).1 rfl
    exact ⟨(asIso (homologyMap p (m : ℤ))).symm.toLinearEquiv.trans
      ((P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ (spherePair m).space m hm).symm.toLinearEquiv.trans e)⟩
  exact rank_disk m

theorem signed_sum [T2Space P.space] (hm : 1 ≤ m) (dom : P = spherePair m ∨ P = diskPair m) :
    ∃ (s : Fin n → ℤ) (o : (H m).obj P ≃ₗ[ℤ] (H m).obj (diskPair m)),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ x : (H m).obj P, (H m).map D.inc x = ∑ i, s i • (H m).map (D.piece i) (o x) := by
  obtain ⟨a⟩ := rank_source hm dom
  obtain ⟨b⟩ := rank_disk m
  let o := a.trans b.symm
  have sign (i : Fin n) : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      ∀ x : (H m).obj P, (H m).map (D.inc ≫ D.localize i) x =
        t • (H m).map (D.piece i ≫ D.localize i) (o x) := by
    have hx : D.center i ∉ P.subspace :=
      fun h => disjoint_left.mp (D.inside i) ⟨_,rfl⟩ h
    have hf : IsIso ((H m).map (D.inc ≫ D.localize i)) :=
      Local.source_iso dom hm (D.center i) hx
    have hg := D.piece_iso i
    exact sign_change a (asIso ((H m).map (D.inc ≫ D.localize i))).toLinearEquiv
      (o.trans (asIso ((H m).map (D.piece i ≫ D.localize i))).toLinearEquiv)
  choose s unit eq using sign
  refine ⟨s,o,unit,fun x => D.detect _ _ ?_⟩
  intro i
  rw [map_sum,Finset.sum_eq_single i]
  · rw [map_zsmul,← ModuleCat.comp_apply,← Functor.map_comp,
      ← ModuleCat.comp_apply,← Functor.map_comp]
    exact eq i x
  · intro j _ h
    rw [map_zsmul,← ModuleCat.comp_apply,← Functor.map_comp,D.off_diagonal h]
    change s j • (0 : (H m).obj (localPair P.space (D.center i))) = 0
    rw [zsmul_zero]
  simp

end Family

theorem sourceSigns : SourceSigns.{u,v} := by
  intro m hm P dom n D
  have : T2Space P.space := by
    rcases dom with rfl|rfl
    · exact inferInstanceAs (T2Space (Sphere (m+1)))
    exact inferInstanceAs (T2Space (Disk m))
  obtain ⟨s,o,unit,eq⟩ := D.signed_sum hm dom
  exact ⟨s,unit,D.raiseSigns s o eq,D.raiseSigns s o eq⟩

theorem degreeDisks : result.{u,v} := of_normalization normalization sourceSigns

end JointTopology.Incidence
