import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftRelativeTower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorUnitDiagrams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftCW

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CellularFiltration
open JointTopology.Bundles.Grass JointTopology.Bundles.Grass.Charts
open JointTopology.Bundles.Grass.Schubert Grassmann.Tower
open P202.Cellular Set Topology
variable {r n : ℕ} {B : BU}

private theorem removeFirst (a : Index (r+1)) (h : dim ℂ a ≤ r) :
    ∃ b : Index r, jump b = a := by
  have zero : a 0 = 0 := by
    by_contra ne
    have lower (j : Fin (r+1)) : j.val + 1 ≤ a j := by
      induction j using Fin.induction with
      | zero => exact Nat.one_le_iff_ne_zero.mpr ne
      | succ i ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (a.strictMono i.castSucc_lt_succ))
    have small := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => show 1 ≤ a j - j.val by have := lower j; omega)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at small
    rw [dim,Complex.finrank_real_complex] at h
    omega
  have pos (j : Fin r) : 0 < a j.succ := by
    exact lt_of_lt_of_le (Nat.succ_pos j.val) (pivot_lower a j.succ)
  let b : Index r := OrderEmbedding.ofStrictMono (fun j : Fin r => a j.succ - 1) (by
    intro i j hij
    have := a.strictMono (Fin.succ_lt_succ_iff.mpr hij)
    have := pos i
    change a i.succ - 1 < a j.succ - 1
    omega)
  refine ⟨b,?_⟩
  ext j
  cases j using Fin.cases with
  | zero => exact (jump_zero b).trans zero.symm
  | succ i =>
    rw [jump_succ]
    exact Nat.sub_add_cancel (pos i)

def patches (B : BU) (n : ℕ) : Set B.Space :=
  ⋃ r ∈ Finset.range (n+1), range (fun v : Plane ℂ r ↑(n+n) =>
    B.tower.inc r (extendPlane le_top v))

theorem compact_patches (B : BU) (n : ℕ) : IsCompact (patches B n) := by
  apply Finset.isCompact_biUnion
  intro r _
  let := compact_planes ℂ r (n+n)
  exact isCompact_range ((B.tower.emb r).continuous.comp (embedding_plane ℂ r (n+n)).continuous)

theorem pivot_support (B : BU) (n : ℕ) (v : Plane ℂ r ⊤) (a : Index r)
    (hp : pivots a v) (hd : dim ℂ a ≤ n) : B.tower.inc r v ∈ patches B n := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
      by_cases hr : r ≤ n
      · have bound : JointTopology.Bundles.Grass.Schubert.bounded a (n+n) := by
          intro j
          have := Finset.single_le_sum (f := fun i => a i - i.val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          rw [dim,Complex.finrank_real_complex] at hd
          omega
        obtain ⟨z,hz⟩ := (stage_iff v _).mpr ((bounded_iff hp _).mp bound)
        exact mem_iUnion₂.mpr ⟨r,Finset.mem_range.mpr (by omega),z,congrArg (B.tower.inc r) hz⟩
      · cases r with
        | zero => omega
        | succ k =>
          obtain ⟨b,rfl⟩ := removeFirst a (by omega)
          obtain ⟨u,hu,rfl⟩ := unjump hp
          have e : B.tower.step k u = up u := by
            have eq : (B.tower.step k u).space = (up u).space := by
              ext z
              exact B.stages.1 k u z
            cases h : B.tower.step k u
            rw [h] at eq
            exact (Plane.mk.injEq ..).mpr eq
          rw [← e,B.tower.compat]
          rw [jump_dim] at hd
          exact ih k (Nat.lt_succ_self k) u b hu hd



theorem skeleton_support (B : BU) (n : ℕ) :
    letI := B.tower.cw
    skeleton B.Space n ⊆ patches B n := by
  let := B.tower.cw
  obtain ⟨M,hM⟩ := B.stages.2.1
  intro x hx
  obtain ⟨r,v,rfl⟩ := B.tower.cover x
  let := (M r).cw
  obtain ⟨i,c,hc⟩ := mem_iUnion₂.mp (show v ∈ ⋃ i, ⋃ c, openCell _ i c by
    rw [CWStructure.cover]; trivial)
  obtain ⟨d,hd⟩ := hM r i c
  have hv : B.tower.inc r v ∈ openCell B.Space i d := hd ▸ mem_image_of_mem _ hc
  obtain ⟨m,hm,hm'⟩ := mem_iUnion₂.mp hx
  obtain ⟨e,he⟩ := mem_iUnion.mp hm'
  have eq : (⟨i,d⟩ : Σ k, Cell B.Space k) = ⟨m,e⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ hv he
  have hi : i = m := congrArg Sigma.fst eq
  apply pivot_support B n v ((M r).label ⟨i,c⟩)
  · rwa [(M r).strata] at hc
  · rw [(M r).dimension]
    omega

theorem compactSkeletonSupport (B : BU) (n : ℕ) :
    letI := B.tower.cw
    ∃ K : Set B.Space, IsCompact K ∧ skeleton B.Space (n : ℤ) ⊆ K :=
  ⟨patches B n, compact_patches B n, skeleton_support B n⟩

open UnitDescent
variable (F : BottSystem B) (M : Realization B) (w : M.Invariance)

theorem of_skeleton (P : Base B) (n : ℕ)
    (h : letI := B.tower.cw
         ∀ x, P.f x ∈ skeleton B.Space n) : Holds M F w P := by
  let E := (construction F M w).exhaustion
  obtain ⟨i,hi⟩ := E.captures _ (compact_patches B n)
  exact of_bound M F w E (.const _ i.down) (fun x => hi (skeleton_support B n (h x)))

open scoped unitInterval
/-- Finite dimension suffices even for an arbitrary number of cells and
an arbitrary, possibly noncellular classifying map. -/
theorem of_dimension (P : Base B) [CWStructure P.X] (n : ℕ)
    (h : ∀ x, x ∈ skeleton P.X n) : Holds M F w P := by
  let := B.tower.cw
  obtain ⟨g,hg,⟨H⟩⟩ := Cellular.relativeCellular
    (P202.Topology.emptySubcomplex P.X) P.f (by simp [Set.MapsTo])
  let Q : Base B := ⟨P.X,g⟩
  let R : Base B := ⟨I × P.X,H.toHomotopy.toContinuousMap⟩
  let a : Over P R := ⟨sectionAt _ 0,H.toHomotopy.map_zero_left⟩
  let b : Over Q R := ⟨sectionAt _ 1,H.toHomotopy.map_one_left⟩
  apply (along M F w a (w a (sectionWeak _ 0))).mpr
  apply (along M F w b (w b (sectionWeak _ 1))).mp
  exact of_skeleton F M w Q n (fun x => hg n (h x))

open P202.Topology P202.Topology.CellularApproximation
variable (P : Base B) [CWStructure P.X]

theorem skeletonClosed (i : ℕ) : IsClosed (skeleton P.X i) := by
  have h := subcomplexClosed (withSkeletonLT (emptySubcomplex P.X) (i+1))
  rw [withSkeletonLT_carrier] at h
  have e : skeletonLT P.X (i+1) = skeleton P.X i := by
    simp only [skeletonLT,skeleton,Nat.lt_succ_iff,Int.ofNat_le]
  simpa [e] using h

def layer (i : Filtration.Index) : Base B :=
  ⟨↥(skeleton P.X i.down),⟨fun x => P.f x.val,P.f.continuous.comp continuous_subtype_val⟩⟩

def layers : Filtration.Tower P where
  stage := layer P
  incl _ := ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩
  step h := ⟨⟨fun x => ⟨x.val,skeleton_mono (Nat.cast_le.mpr h) x.property⟩,
    continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩
  triangle _ _ := rfl
  embedding i := (skeletonClosed P i.down).isClosedEmbedding_subtypeVal
  cofinal K hk := by
    let := isCompact_iff_compactSpace.mp hk
    obtain ⟨S,hs,hg⟩ := compactImageFiniteSupport (⟨Subtype.val,continuous_subtype_val⟩ : C(↥K,P.X))
    obtain ⟨N,hN⟩ := (hs.image Sigma.fst).exists_le
    refine ⟨⟨N⟩,fun x hx => ?_⟩
    obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp (hg (mem_range_self (⟨x,hx⟩ : K)))
    have h : n ≤ N := hN _ ⟨⟨n,c.val⟩,c.property,rfl⟩
    exact ⟨⟨x,mem_iUnion₂.mpr ⟨n,Nat.cast_le.mpr h,mem_iUnion.mpr ⟨c.val,hc⟩⟩⟩,rfl⟩


variable (cell : letI := B.tower.cw
    ∀ n : ℕ, MapsTo P.f (skeleton P.X n) (skeleton B.Space n))

include cell in
theorem layer_units (i : Filtration.Index) : Holds M F w ((layers P).stage i) :=
  of_skeleton F M w (layer P i) i.down (fun x => cell i.down x.property)

open UnitDescent.Restrictions

/-- Compactness of the spaces of possible choices suffices even when the
images of the restriction maps keep shrinking. -/
theorem compact_delta [Preadditive H] (D : Filtration.Index ⥤ H) (Z : H)
    [∀ i, TopologicalSpace (atStage D Z i)] [∀ i, CompactSpace (atStage D Z i)]
    [∀ i, T2Space (atStage D Z i)]
    (hc : ∀ i (b : atStage D Z i), Continuous (fun x : atStage D Z (i+1) =>
      b + transition D (Nat.le_succ i) ≫ x)) :
    Function.Surjective (TelescopeSpec.delta D Z) := by
  intro t
  let b : ∀ i, atStage D Z i := fun i => t ⟨i⟩
  let U (i : ℕ) := {x : ∀ j, atStage D Z j |
    x i = b i + transition D (Nat.le_succ i) ≫ x (i+1)}
  have closed (i : ℕ) : IsClosed (U i) :=
    isClosed_eq (continuous_apply i) ((hc i (b i)).comp (continuous_apply (i+1)))
  have finite (s : Finset ℕ) : (⋂ i ∈ s, U i).Nonempty := by
    let N := s.sup id + 1
    let x : ∀ i, atStage D Z i := fun i => if h : i ≤ N then back D Z b h 0 else 0
    refine ⟨x,mem_iInter₂.mpr ?_⟩
    intro i hi
    have e : i+1 ≤ N := Nat.succ_le_succ (Finset.le_sup (f := id) hi)
    change x i = b i + transition D (Nat.le_succ i) ≫ x (i+1)
    rw [show x i = back D Z b (Nat.le_of_succ_le e) 0 from dite_eq_left _,
      show x (i+1) = back D Z b e 0 from dite_eq_left _]
    exact Nat.decreasingInduction_succ_left (motive := fun n _ => atStage D Z n)
      (fun n _ a => b n + transition D (Nat.le_succ n) ≫ a) 0 e _
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty closed finite
  refine ⟨fun i => x i.down,?_⟩
  funext i
  change x i.down - transition D (Nat.le_succ i.down) ≫ x (i.down+1) = b i.down
  exact sub_eq_iff_eq_add.mpr (mem_iInter.mp hx i.down)

open JointGeometry.StableModels.SuspensionGeometry.Specs
abbrev groups (i : ℕ) (S : H ≌ H) :=
  atStage ((layers P).diagram M ⋙ L) (S.inverse.obj (M.T P)) i

include cell in
theorem left_of_compact_groups [Preadditive H] (S : H ≌ H)
    (hs : Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ S.functor))
    [∀ i, TopologicalSpace (groups M P i S)] [∀ i, CompactSpace (groups M P i S)]
    [∀ i, T2Space (groups M P i S)]
    (hc : ∀ i (b : groups M P i S), Continuous (fun x : groups M P (i+1) S =>
      b + transition ((layers P).diagram M ⋙ L) (Nat.le_succ i) ≫ x)) :
    let A := (construction F M w).toBinaryModel w
    letI := A.day.derivedTensor
    A.ext (point B) P = leftExterior M F A.day.e w A.u P := by
  apply (left_iff F M w P).mp
  apply (cancel_mono (leftTransport M F w P).hom).mp
  have parts (i : Filtration.Index) :
      M.arrow ((layers P).incl i) ≫ leftMap F M w P true ≫ (leftTransport M F w P).hom =
      M.arrow ((layers P).incl i) ≫ leftMap F M w P false ≫ (leftTransport M F w P).hom := by
    rw [← Category.assoc,← Category.assoc (M.arrow _),left_natural,left_natural,
      ((holds_iff M F w _).mp (layer_units F M w P cell i)).1]
  obtain ⟨_,y,_,_,iff⟩ := tower_obstruction M (layers P) _ _ parts S hs
  exact iff.mpr (compact_delta _ _ hc y)

end CellularFiltration

namespace InverseTower
open Set
universe u
variable {G : ℕ → Type u} (f : ∀ i, G (i+1) → G i)

abbrev Family (G : ℕ → Type u) := ∀ i, Set (G i)

def shift (U : Family G) : Family G := fun i => f i '' U (i+1)

/-- Start with all choices. Restrict from the next stage, and at a limit
keep just those choices surviving every earlier restriction. -/
inductive Cut : Family G → Prop
  | all : Cut (fun _ => univ)
  | restrict {U} : Cut U → Cut (shift f U)
  | meet (s : Set (Family G)) : (∀ U ∈ s, Cut U) → Cut (sInf s)

theorem shift_mono : Monotone (shift f) :=
  fun _ _ h i => image_mono (h (i+1))

theorem nested {U V : Family G} (hu : Cut f U) (hv : Cut f V) :
    U ≤ V ∨ V ≤ U := by
  induction hu generalizing V with
  | all => exact Or.inr (fun _ => subset_univ _)
  | @restrict U hu ih =>
    induction hv with
    | all => exact Or.inl (fun _ => subset_univ _)
    | @restrict V hv _ =>
      exact (ih hv).imp (fun h => shift_mono f h) (fun h => shift_mono f h)
    | meet s hs h =>
      by_cases a : ∀ V ∈ s, shift f U ≤ V
      · exact Or.inl (le_sInf a)
      push Not at a
      obtain ⟨V,hV,e⟩ := a
      exact Or.inr ((sInf_le hV).trans ((h V hV).resolve_left e))
  | meet s hs ih =>
    by_cases a : ∀ U ∈ s, V ≤ U
    · exact Or.inr (le_sInf a)
    push Not at a
    obtain ⟨U,hU,e⟩ := a
    exact Or.inl ((sInf_le hU).trans ((ih U hU hv).resolve_right e))

def core : Family G := sInf {U | Cut f U}

theorem survives {x : ∀ i, G i} (hx : ∀ i, x i = f i (x (i+1)))
    {U : Family G} (h : Cut f U) (i : ℕ) : x i ∈ U i := by
  induction h generalizing i with
  | all => trivial
  | restrict _ ih => exact ⟨_,ih _,(hx i).symm⟩
  | meet s hs ih =>
    have l : (fun j => ({x j} : Set (G j))) ≤ sInf s :=
      le_sInf fun U hU j => singleton_subset_iff.mpr (ih U hU j)
    exact l i (mem_singleton _)

theorem core_cut : Cut f (core f) := Cut.meet _ (fun _ h => h)

theorem of_core (h : (core f 0).Nonempty) : ∃ x : ∀ i, G i, ∀ i, x i = f i (x (i+1)) := by
  have inc : core f ≤ shift f (core f) :=
    sInf_le (show Cut f (shift f (core f)) from .restrict (core_cut f))
  have lift (i : ℕ) (x : ↥(core f i)) : ∃ z : ↥(core f (i+1)), x.val = f i z.val := by
    obtain ⟨z,hz,hx⟩ := inc i x.property
    exact ⟨⟨z,hz⟩,hx.symm⟩
  choose step eq using lift
  obtain ⟨z,hz⟩ := h
  let x : ∀ i, ↥(core f i) := Nat.rec ⟨z,hz⟩ step
  exact ⟨fun i => (x i).val,fun i => eq i (x i)⟩


theorem meet_mem {s : Set (Family G)} {i : ℕ} {x : G i} :
    x ∈ (sInf s) i ↔ ∀ U ∈ s, x ∈ U i := by
  refine ⟨fun hx U hU => (sInf_le hU : sInf s ≤ U) i hx,?_⟩
  let V : Family G := fun j => {y | ∀ U ∈ s, y ∈ U j}
  have h : V ≤ sInf s := le_sInf (fun U hU j _ hy => hy U hU)
  exact fun hx => h i hx

/-- The intersection only uses nonempty sets at the specified index.
The choices at different indices need not be compatible. -/
def locallySurvives (i : ℕ) : Prop :=
  ∃ x : G i, ∀ U, Cut f U → (U i).Nonempty → x ∈ U i

theorem compatible_iff [∀ i, Nonempty (G i)] :
    (∃ x : ∀ i, G i, ∀ i, x i = f i (x (i+1))) ↔ ∀ i, locallySurvives f i := by
  constructor
  · rintro ⟨x,hx⟩ i
    exact ⟨x i,fun U hu _ => survives f hx hu i⟩
  intro h
  have every {U} (hu : Cut f U) (i : ℕ) : (U i).Nonempty := by
    induction hu generalizing i with
    | all => exact univ_nonempty
    | restrict _ ih => exact (ih (i+1)).image (f i)
    | meet s hs ih =>
      obtain ⟨x,hx⟩ := h i
      exact ⟨x,meet_mem.mpr fun U hU => hx U (hs U hU) (ih U hU i)⟩
  exact of_core f (every (core_cut f) 0)

end InverseTower

namespace CellularFiltration
open UnitDescent UnitDescent.Restrictions InverseTower Set
open JointGeometry.StableModels.SuspensionGeometry.Specs
variable [Preadditive H] (D : Filtration.Index ⥤ H) (Z : H) (y : ∀ j, D.obj j ⟶ Z)

def affineStep (i : ℕ) (x : atStage D Z (i+1)) : atStage D Z i :=
  y ⟨i⟩ + transition D (Nat.le_succ i) ≫ x

theorem delta_iff_survival :
    (∃ x, TelescopeSpec.delta D Z x = y) ↔ ∀ i, locallySurvives (affineStep D Z y) i := by
  rw [← compatible_iff]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨fun i => x ⟨i⟩,fun i => sub_eq_iff_eq_add.mp (congrFun hx ⟨i⟩)⟩
  · rintro ⟨x,hx⟩
    refine ⟨fun i => x i.down,?_⟩
    funext i
    exact sub_eq_iff_eq_add.mpr (hx i.down)

/-- The surviving sets are empty or translates of subgroups. -/
theorem affine_cut {U} (hu : Cut (affineStep D Z y) U) (i : ℕ)
    {x z t : atStage D Z i} (hx : x ∈ U i) (hz : z ∈ U i) (ht : t ∈ U i) :
    x - z + t ∈ U i := by
  induction hu generalizing i with
  | all => trivial
  | restrict h ih =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hz
    obtain ⟨c,hc,rfl⟩ := ht
    refine ⟨a-b+c,ih _ ha hb hc,?_⟩
    simp only [affineStep,Preadditive.comp_add,Preadditive.comp_sub]
    abel
  | meet s hs ih =>
    exact meet_mem.mpr fun V hv => ih V hv i (meet_mem.mp hx V hv)
      (meet_mem.mp hz V hv) (meet_mem.mp ht V hv)

theorem cut_add_global {U} (hu : Cut (affineStep D Z y) U)
    (g : ∀ i, D.obj i ⟶ Z) (hg : TelescopeSpec.delta D Z g = 0)
    (i : ℕ) {x : atStage D Z i} (hx : x ∈ U i) : x + g ⟨i⟩ ∈ U i := by
  induction hu generalizing i with
  | all => trivial
  | restrict h ih =>
    obtain ⟨a,ha,rfl⟩ := hx
    refine ⟨_,ih _ ha,?_⟩
    have he : g ⟨i⟩ = transition D (Nat.le_succ i) ≫ g ⟨i+1⟩ :=
      sub_eq_zero.mp (congrFun hg ⟨i⟩)
    rw [affineStep,Preadditive.comp_add,← he,← add_assoc]
    rfl
  | meet s hs ih =>
    exact meet_mem.mpr fun V hv => ih V hv i (meet_mem.mp hx V hv)


/-- Only the nonempty restrictions at this index are tested. -/
def slices (i : ℕ) : Set (Set (atStage D Z i)) :=
  {s | s.Nonempty ∧ ∃ U, Cut (affineStep D Z y) U ∧ s = U i}

theorem slices_nested (i : ℕ) {s t} (hs : s ∈ slices D Z y i)
    (ht : t ∈ slices D Z y i) : s ⊆ t ∨ t ⊆ s := by
  obtain ⟨_,U,hu,rfl⟩ := hs
  obtain ⟨_,V,hv,rfl⟩ := ht
  exact (nested _ hu hv).imp (fun h => h i) (fun h => h i)

theorem slices_inter (i : ℕ) :
    (⋂₀ slices D Z y i).Nonempty ↔ locallySurvives (affineStep D Z y) i := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,fun U hU hn => mem_sInter.mp hx _ ⟨hn,U,hU,rfl⟩⟩
  · rintro ⟨x,hx⟩
    refine ⟨x,mem_sInter.mpr ?_⟩
    rintro _ ⟨hn,U,hU,rfl⟩
    exact hx U hU hn

theorem escape (i : ℕ) (bad : ¬ locallySurvives (affineStep D Z y) i)
    [TopologicalSpace (atStage D Z i)]
    (cl : ∀ s ∈ slices D Z y i, IsClosed s)
    {K : Set (atStage D Z i)} (hk : IsCompact K) :
    ∃ s ∈ slices D Z y i, Disjoint K s := by
  let I := ↥(slices D Z y i)
  have : Nonempty I := ⟨⟨univ,univ_nonempty,_,Cut.all,rfl⟩⟩
  have hd : Directed (· ⊇ ·) (fun s : I => s.val) := by
    intro a b
    rcases slices_nested D Z y i a.property b.property with h|h
    · exact ⟨a,Subset.rfl,h⟩
    · exact ⟨b,h,Subset.rfl⟩
  have dis : Disjoint K (⋂ s : I, s.val) := by
    apply Set.disjoint_left.mpr
    intro x _ hx
    apply bad
    apply (slices_inter D Z y i).mp
    exact ⟨x,mem_sInter.mpr fun s hs => mem_iInter.mp hx ⟨s,hs⟩⟩
  obtain ⟨s,h⟩ := hk.elim_directed_family_closed _ (fun s => cl _ s.property) dis hd
  exact ⟨_,s.property,h⟩

open P202.Cellular
variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (P : Base B) [CWStructure P.X]
    (cell : letI := B.tower.cw
      ∀ n : ℕ, MapsTo P.f (skeleton P.X n) (skeleton B.Space n))

include cell in
theorem left_intersection_test (S : H ≌ H)
    (hs : Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ S.functor)) :
    let A := (construction F M w).toBinaryModel w
    letI := A.day.derivedTensor
    let E := (layers P).diagram M ⋙ L
    let V := S.inverse.obj (M.T P)
    ∃ (l : ((∀ i, E.obj i ⟶ V) ⧸ (TelescopeSpec.delta E V).range) →+
        (M.T P ⟶ S.functor.obj V)) (t : ∀ i, E.obj i ⟶ V),
      Function.Injective l ∧
      l (QuotientAddGroup.mk t) =
        ((leftMap F M w P true ≫ (leftTransport M F w P).hom) -
         (leftMap F M w P false ≫ (leftTransport M F w P).hom)) ≫
          (S.counitIso.app (M.T P)).inv ∧
      (A.ext (point B) P = leftExterior M F A.day.e w A.u P ↔
        ∀ i, (⋂₀ slices E V t i).Nonempty) := by
  let := (construction F M w).day.derivedTensor
  have parts (i : Filtration.Index) :
      M.arrow ((layers P).incl i) ≫ leftMap F M w P true ≫ (leftTransport M F w P).hom =
      M.arrow ((layers P).incl i) ≫ leftMap F M w P false ≫ (leftTransport M F w P).hom := by
    rw [← Category.assoc,← Category.assoc (M.arrow _),left_natural,left_natural,
      ((holds_iff M F w _).mp (layer_units F M w P cell i)).1]
  obtain ⟨l,t,inj,eq,h⟩ := tower_obstruction M (layers P) _ _ parts S hs
  refine ⟨l,t,inj,eq,?_⟩
  rw [cancel_mono,delta_iff_survival] at h
  exact ((left_iff F M w P).symm.trans h).trans
    (forall_congr' fun i => (slices_inter _ _ t i).symm)

end CellularFiltration

namespace InverseTower
open Set
universe u
variable {G : ℕ → Type u} (f g : ∀ i, G (i+1) → G i) (e : ∀ i, G i ≃ G i)
    (comm : ∀ i x, e i (f i x) = g i (e (i+1) x))

include comm in
theorem pull_cut {U} (h : Cut g U) :
    Cut f (fun i => e i ⁻¹' U i) := by
  induction h with
  | all => exact Cut.all
  | @restrict U h ih =>
    have a : (fun i => e i ⁻¹' shift g U i) = shift f (fun i => e i ⁻¹' U i) := by
      funext i
      ext x
      constructor
      · rintro ⟨y,hy,eq⟩
        obtain ⟨z,rfl⟩ := (e (i+1)).surjective y
        exact ⟨z,hy,(e i).injective ((comm i z).trans eq)⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨_,hy,(comm i y).symm⟩
    rw [a]
    exact .restrict ih
  | meet s hs ih =>
    let p : Family G → Family G := fun V i => e i ⁻¹' V i
    have a : (fun i => e i ⁻¹' sInf s i) = sInf (p '' s) := by
      funext i
      ext x
      simp only [mem_preimage,meet_mem,forall_mem_image,p]
    rw [a]
    apply Cut.meet
    rintro _ ⟨U,hU,rfl⟩
    exact ih U hU

include comm in
theorem transport_survival (i : ℕ) (h : locallySurvives f i) : locallySurvives g i := by
  obtain ⟨x,hx⟩ := h
  refine ⟨e i x,?_⟩
  rintro U hU ⟨y,hy⟩
  obtain ⟨z,rfl⟩ := (e i).surjective y
  exact hx _ (pull_cut f g e comm hU) ⟨z,hy⟩

end InverseTower

namespace CellularFiltration
open UnitDescent UnitDescent.Restrictions InverseTower Set
open JointGeometry.StableModels.SuspensionGeometry.Specs
variable [Preadditive H] (D : Filtration.Index ⥤ H) (Z : H)

theorem survival_of_class {y z : ∀ i, D.obj i ⟶ Z}
    (h : (QuotientAddGroup.mk y : _ ⧸ (TelescopeSpec.delta D Z).range) =
      QuotientAddGroup.mk z) (i : ℕ) :
    locallySurvives (affineStep D Z y) i → locallySurvives (affineStep D Z z) i := by
  have hz : z - y ∈ (TelescopeSpec.delta D Z).range := by
    rw [← QuotientAddGroup.eq_zero_iff,QuotientAddGroup.mk_sub,h,sub_self]
  obtain ⟨x,hx⟩ := hz
  let e : ∀ i, atStage D Z i ≃ atStage D Z i := fun i => Equiv.addRight (x ⟨i⟩)
  apply transport_survival _ _ e
  intro j a
  have he : x ⟨j⟩ - transition D (Nat.le_succ j) ≫ x ⟨j+1⟩ = z ⟨j⟩ - y ⟨j⟩ :=
    congrFun hx ⟨j⟩
  change y ⟨j⟩ + transition D (Nat.le_succ j) ≫ a + x ⟨j⟩ =
    z ⟨j⟩ + transition D (Nat.le_succ j) ≫ (a + x ⟨j+1⟩)
  rw [Preadditive.comp_add,sub_eq_iff_eq_add.mp he]
  abel

theorem miss_finite (y : ∀ i, D.obj i ⟶ Z) (i : ℕ)
    (bad : ¬ locallySurvives (affineStep D Z y) i)
    (K : Set (atStage D Z i)) (hk : K.Finite) :
    ∃ s ∈ slices D Z y i, Disjoint K s := by
  letI : TopologicalSpace (atStage D Z i) := ⊥
  letI : DiscreteTopology (atStage D Z i) := ⟨rfl⟩
  exact escape D Z y i bad (fun _ _ => isClosed_discrete _) hk.isCompact


/-- Escaping sets can be chosen to miss whole translates of compatible
families, even if a different Milnor representative is used at each level. -/
theorem escape_class (y : ∀ i, D.obj i ⟶ Z) (i : ℕ)
    (bad : ¬ locallySurvives (affineStep D Z y) i)
    (z : ∀ i, D.obj i ⟶ Z)
    (hz : (QuotientAddGroup.mk z : _ ⧸ (TelescopeSpec.delta D Z).range) =
      QuotientAddGroup.mk y)
    (K : Set (atStage D Z i)) (hk : K.Finite) :
    ∃ s ∈ slices D Z z i, ∀ x ∈ K, ∀ g ∈ (TelescopeSpec.delta D Z).ker,
      x + g ⟨i⟩ ∉ s := by
  obtain ⟨s,hs,miss⟩ := miss_finite D Z z i
    (fun h => bad (survival_of_class D Z hz i h)) K hk
  refine ⟨s,hs,?_⟩
  obtain ⟨_,U,hu,rfl⟩ := hs
  intro x hx g hg h
  have hneg : TelescopeSpec.delta D Z (-g) = 0 := AddMonoidHom.mem_ker.mp
    ((TelescopeSpec.delta D Z).ker.neg_mem hg)
  have := cut_add_global D Z z hu (-g) hneg i h
  apply Set.disjoint_left.mp miss hx
  simpa using this

open P202.Cellular

/-- A failure for the chosen pairing forces an obstruction at a single
skeleton, uniform over all representatives of the same Milnor class. -/
theorem failure_at_one_skeleton {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (P : Base B) (hp : LeftCellular P)
    (S : H ≌ H) (hs : Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ S.functor))
    (failure : let A := (construction F M w).toBinaryModel w
               letI := A.day.derivedTensor
               A.ext (point B) P ≠ leftExterior M F A.day.e w A.u P) :
    ∃ cw : CWStructure P.X, letI := cw
      let E := (layers P).diagram M ⋙ L
      let V := S.inverse.obj (M.T P)
      let d := TelescopeSpec.delta E V
      ∃ (l : ((∀ i, E.obj i ⟶ V) ⧸ d.range) →+ (M.T P ⟶ S.functor.obj V))
        (q : (∀ i, E.obj i ⟶ V) ⧸ d.range) (i : ℕ),
        Function.Injective l ∧
        l q = ((leftMap F M w P true ≫ (leftTransport M F w P).hom) -
               (leftMap F M w P false ≫ (leftTransport M F w P).hom)) ≫
                 (S.counitIso.app (M.T P)).inv ∧
        ∀ z : ∀ j, E.obj j ⟶ V, QuotientAddGroup.mk z = q →
        ∀ K : Set (atStage E V i), K.Finite →
        ∃ s ∈ slices E V z i, ∀ x ∈ K, ∀ g ∈ d.ker, x + g ⟨i⟩ ∉ s := by
  obtain ⟨cw,cell⟩ := hp
  let := cw
  obtain ⟨l,y,inj,eq,test⟩ := left_intersection_test F M w P cell S hs
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => failure (test.mpr h))
  refine ⟨cw,l,QuotientAddGroup.mk y,i,inj,eq,?_⟩
  exact escape_class _ _ y i (fun h => hi ((slices_inter _ _ y i).mpr h))

end CellularFiltration

namespace RelativeTower
open CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open TelescopeSpec (next Tel)
local notation "I₀" => Filtration.Index
variable [p : Preadditive H]

theorem vanish (C : I₀ ⥤ H)
    (kill : ∀ A, CompactSpec.Compact A → ∀ i (f : A ⟶ C.obj i),
      ∃ k, ∃ h : i ≤ k, f ≫ C.map (homOfLE h) = 0)
    {Z : H} (x : ∀ i, C.obj i ⟶ Z)
    (hx : ∀ i, C.map (TelescopeSpec.step i) ≫ x (next i) = x i) : ∀ i, x i = 0 := by
  obtain ⟨c,hc⟩ := Telescope.existence C
  obtain ⟨y,hy⟩ := Telescope.factor hc x (fun i => (hx i).symm)
  have hz (A) (ha : CompactSpec.Compact A) (f : A ⟶ c.pt) : f = 0 := by
    obtain ⟨i,g,rfl⟩ := (Telescope.compactMaps C c hc A ha).1 f
    obtain ⟨k,h,hk⟩ := kill A ha i g
    rw [← c.w (homOfLE h),← Category.assoc,hk,zero_comp]
  have : IsIso (0 : c.pt ⟶ c.pt) := by
    apply Telescope.detect
    intro j
    let A := L.obj (convenientShift j Triangles.sphereSeq.{0})
    have ha : CompactSpec.Compact A := Compactness.sphereCompact ⟨_,j,rfl,⟨Iso.refl _⟩⟩
    obtain ⟨a,rep⟩ := Triangles.repAll.{0} j
    have eq : (Triangles.P j).map (0 : c.pt ⟶ c.pt) = 𝟙 _ := by
      apply ConcreteCategory.hom_ext
      intro v
      obtain ⟨f,hf⟩ := (rep c.pt).2 ((Triangles.P j).map (0 : c.pt ⟶ c.pt) v)
      obtain ⟨g,hg⟩ := (rep c.pt).2 v
      rw [hz A ha f] at hf
      rw [hz A ha g] at hg
      exact hf.symm.trans hg
    rw [eq]
    infer_instance
  have ey : y = 0 := by rw [← cancel_epi (0 : c.pt ⟶ c.pt),zero_comp,zero_comp]
  intro i
  rw [← hy,ey,comp_zero]

variable {D : I₀ ⥤ ConvenientSpectrum.{0}} (c : Cocone D)

abbrev rel (i : I₀) := L.obj (convenientMappingCofiber (c.ι.app i))
abbrev inc (i : I₀) := L.map (convenientCofiberInclusion (c.ι.app i))
abbrev bd (i : I₀) := L.map (convenientBoundary (c.ι.app i))

theorem transitions :
    ∃ q : ∀ i, rel c i ⟶ rel c (next i), ∀ i,
      inc c i ≫ q i = inc c (next i) ∧
      q i ≫ bd c (next i) = bd c i ≫ (D ⋙ suspensionFunctor ⋙ L).map (TelescopeSpec.step i) := by
  have ex (i : I₀) : ∃ a : rel c i ⟶ rel c (next i),
      inc c i ≫ a = inc c (next i) ∧
      a ≫ bd c (next i) = bd c i ≫ (D ⋙ suspensionFunctor ⋙ L).map (TelescopeSpec.step i) := by
    obtain ⟨a,_,ha,hb⟩ := Triangles.coneMapExists (D.map (TelescopeSpec.step i)) (𝟙 c.pt)
      (show c.ι.app i ≫ 𝟙 _ = D.map (TelescopeSpec.step i) ≫ c.ι.app (next i) by rw [Category.comp_id,c.w])
    refine ⟨L.map a,?_,?_⟩
    · unfold inc
      rw [← L.map_comp,ha,Category.id_comp]
    · unfold bd
      rw [← L.map_comp,← hb,L.map_comp]
      rfl
  choose q h using ex
  exact ⟨q,h⟩

theorem relative_vanish
    (hc : Tel (D ⋙ L) (L.mapCocone c))
    (hs : Tel (D ⋙ suspensionFunctor ⋙ L) ((suspensionFunctor ⋙ L).mapCocone c))
    (q : ∀ i, rel c i ⟶ rel c (next i))
    (hq : ∀ i, inc c i ≫ q i = inc c (next i) ∧
      q i ≫ bd c (next i) = bd c i ≫ (D ⋙ suspensionFunctor ⋙ L).map (TelescopeSpec.step i))
    {Z : H} (x : ∀ i, rel c i ⟶ Z)
    (hx : ∀ i, q i ≫ x (next i) = x i) : ∀ i, x i = 0 := by
  let down : I₀ ⥤ ℕ := (show Monotone (ULift.down : I₀ → ℕ) from fun _ _ h => h).functor
  let m : ∀ n : ℕ, rel c ⟨n⟩ ⟶ rel c ⟨n+1⟩ := fun n => q ⟨n⟩
  let C := down ⋙ CategoryTheory.Functor.ofSequence m
  have hm (i : I₀) : C.map (TelescopeSpec.step i) = q i :=
    CategoryTheory.Functor.ofSequence_map_homOfLE_succ m i.down
  have hb {i k} (u : i ⟶ k) : inc c i ≫ C.map u = inc c k := by
    have h := Telescope.natural (F := (CategoryTheory.Functor.const I₀).obj (L.obj c.pt))
      (G := C) (inc c) (fun j => by rw [hm,(hq j).1]; exact Category.id_comp _) u
    exact h.symm.trans (Category.id_comp _)
  have hd {i k} (u : i ⟶ k) : C.map u ≫ bd c k =
      bd c i ≫ (D ⋙ suspensionFunctor ⋙ L).map u :=
    Telescope.natural (F := C) (G := D ⋙ suspensionFunctor ⋙ L) (bd c)
      (fun j => by rw [hm]; exact (hq j).2) u
  refine vanish C ?_ x (fun i => by rw [hm]; exact hx i)
  intro A ha i f
  have hz : (f ≫ bd c i) ≫ ((suspensionFunctor ⋙ L).mapCocone c).ι.app i = 0 :=
    (((Triangles.exactness p (c.ι.app i)).2.2 A).2 _).mpr ⟨f,rfl⟩
  obtain ⟨k,h,hk⟩ := (Telescope.compactMaps _ _ hs A ha).2 i _ hz
  have hf : (f ≫ C.map (homOfLE h)) ≫ bd c k = 0 := by
    rw [Category.assoc,hd,← Category.assoc]
    exact hk
  obtain ⟨a,ea⟩ := (((Triangles.exactness p (c.ι.app k)).2.1 A).2 _).mp hf
  obtain ⟨j,g,eg⟩ := (Telescope.compactMaps _ _ hc A ha).1 a
  let l := max k j
  let u : k ⟶ l := homOfLE (le_max_left _ _)
  let v : j ⟶ l := homOfLE (le_max_right _ _)
  refine ⟨l,h.trans (le_max_left _ _),?_⟩
  rw [Subsingleton.elim (homOfLE (h.trans (le_max_left k j))) (homOfLE h ≫ u),
    C.map_comp,← Category.assoc,← ea]
  change (a ≫ inc c k) ≫ C.map u = 0
  rw [Category.assoc,hb,← eg,← (L.mapCocone c).w v,← Category.assoc]
  exact (((Triangles.exactness p (c.ι.app l)).1 A).2 _).mpr
    ⟨g ≫ (D ⋙ L).map v,rfl⟩

open ThomLevels Filtration
variable {B : BU} (M : Realization B) {P : Base B}

theorem suspended (X : Tower P) :
    Tel (X.diagram M ⋙ suspensionFunctor ⋙ L)
      ((suspensionFunctor ⋙ L).mapCocone (X.cone M)) := by
  apply Telescope.unions (X.diagram M ⋙ suspensionFunctor) (suspensionFunctor.mapCocone (X.cone M))
  intro n
  apply cellsOfFamily
  apply Telescope.suspendFamily ((M.obj P).E.property n)
    (f := fun i => (M.map (X.incl i)).hom.level n)
  let r := n / 2
  choose u hu using fun i => M.formula (X.incl i) r
  have h : Family u :=
    ⟨fun i => closedLevel (X.embedding i) (hu i).2.2 (closedQuotient P M.A r),
      finalLevels X.cofinal X.embedding (fun i => (hu i).2.2)⟩
  by_cases e : n = 2*r
  · rw [e]
    exact changeFamily (fun i => ((M.obj (X.stage i)).stages r).1)
      ((M.obj P).stages r).1 (fun i => (hu i).1) h
  · rw [show n = 2*r+1 by dsimp [r] at *; omega]
    exact changeFamily (fun i => ((M.obj (X.stage i)).stages r).2.1)
      ((M.obj P).stages r).2.1 (fun i => (hu i).2.1)
      (Telescope.suspendFamily (levelCG P M.A r) h)

open CellularFiltration UnitDescent UnitDescent.Restrictions P202.Cellular
variable (F : BottSystem B) (w : M.Invariance) (P : Base B) [CWStructure P.X]

def defect : M.T P ⟶ M.T P :=
  (leftMap F M w P true - leftMap F M w P false) ≫ (leftTransport M F w P).hom

theorem lifts (cell : letI := B.tower.cw
    ∀ n : ℕ, Set.MapsTo P.f (skeleton P.X n) (skeleton B.Space n)) :
    let t := (layers P).cone M
    ∃ x : ∀ i, rel t i ⟶ M.T P, ∀ i, inc t i ≫ x i = defect M F w P := by
  let t := (layers P).cone M
  have ex (i : I₀) : ∃ a : rel t i ⟶ M.T P, inc t i ≫ a = defect M F w P := by
    apply (((Triangles.exactness p (((layers P).cone M).ι.app i)).1 (M.T P)).1 _).mp
    change M.arrow ((layers P).incl i) ≫ defect M F w P = 0
    rw [defect,← Category.assoc,Preadditive.comp_sub,left_natural,left_natural,
      ((holds_iff M F w _).mp (layer_units F M w P cell i)).1,sub_self,zero_comp]
  choose q h using ex
  exact ⟨q,h⟩


theorem boundary_delta {Z : H}
    (y : ∀ i, (D ⋙ suspensionFunctor ⋙ L).obj i ⟶ Z)
    (hy : ∀ i, bd c i ≫ y i = 0) :
    ∃ a, TelescopeSpec.delta (D ⋙ suspensionFunctor ⋙ L) Z a = y := by
  let s := (suspensionFunctor ⋙ L).mapCocone c
  have h (i) : ∃ b : s.pt ⟶ Z, s.ι.app i ≫ b = y i :=
    (((Triangles.exactness p (c.ι.app i)).2.2 Z).1 _).mp (hy i)
  choose b hb using h
  let t : ℕ → (s.pt ⟶ Z) := Nat.rec 0 (fun n v => v - b ⟨n⟩)
  refine ⟨fun i => s.ι.app i ≫ t i.down,?_⟩
  funext i
  change s.ι.app i ≫ t i.down - (D ⋙ suspensionFunctor ⋙ L).map (TelescopeSpec.step i) ≫
    s.ι.app (next i) ≫ (t i.down - b i) = y i
  rw [← Category.assoc,s.w,Preadditive.comp_sub,hb,sub_sub_cancel]

theorem delta_test
    (hc : Tel (D ⋙ L) (L.mapCocone c))
    (hs : Tel (D ⋙ suspensionFunctor ⋙ L) ((suspensionFunctor ⋙ L).mapCocone c))
    (q : ∀ i, rel c i ⟶ rel c (next i))
    (hq : ∀ i, inc c i ≫ q i = inc c (next i) ∧
      q i ≫ bd c (next i) = bd c i ≫ (D ⋙ suspensionFunctor ⋙ L).map (TelescopeSpec.step i))
    {Z : H} (e : L.obj c.pt ⟶ Z) (x : ∀ i, rel c i ⟶ Z)
    (hx : ∀ i, inc c i ≫ x i = e)
    (y : ∀ i, (D ⋙ suspensionFunctor ⋙ L).obj i ⟶ Z)
    (hy : ∀ i, bd c i ≫ y i = x i - q i ≫ x (next i)) :
    e = 0 ↔ ∃ a, TelescopeSpec.delta (D ⋙ suspensionFunctor ⋙ L) Z a = y := by
  let E := D ⋙ suspensionFunctor ⋙ L
  have eq (a : ∀ i, E.obj i ⟶ Z) (i) :
      bd c i ≫ TelescopeSpec.delta E Z a i =
        bd c i ≫ a i - q i ≫ bd c (next i) ≫ a (next i) := by
    change bd c i ≫ (a i - E.map (TelescopeSpec.step i) ≫ a (next i)) = _
    rw [Preadditive.comp_sub,← Category.assoc (q i),(hq i).2,Category.assoc]
  constructor
  · intro he
    have ha (i) : ∃ v : E.obj i ⟶ Z, bd c i ≫ v = x i :=
      (((Triangles.exactness p (c.ι.app i)).2.1 Z).1 _).mp ((hx i).trans he)
    choose a ha using ha
    obtain ⟨b,hb⟩ := boundary_delta c (y - TelescopeSpec.delta E Z a) (by
      intro i
      rw [Pi.sub_apply,Preadditive.comp_sub,hy,eq,ha,ha,sub_self])
    refine ⟨b+a,?_⟩
    rw [map_add,hb,sub_add_cancel]
  · rintro ⟨a,ea⟩
    have hv := relative_vanish c hc hs q hq (fun i => x i - bd c i ≫ a i) (by
      intro i
      have hi := hy i
      rw [← ea,eq] at hi
      rw [Preadditive.comp_sub]
      rw [sub_eq_iff_eq_add.mp hi.symm]
      abel)
    let i : I₀ := ⟨0⟩
    rw [← hx i,sub_eq_zero.mp (hv i)]
    exact (((Triangles.exactness p (c.ι.app i)).2.1 Z).1 _).mpr ⟨a i,rfl⟩


/-- Naturality modulo coboundaries, including changes of lifts (identity square). -/
theorem delta_natural
    (hc : Tel (D ⋙ L) (L.mapCocone c))
    (hs : Tel (D ⋙ suspensionFunctor ⋙ L) ((suspensionFunctor ⋙ L).mapCocone c))
    (q : ∀ i, rel c i ⟶ rel c (next i))
    (hq : ∀ i, inc c i ≫ q i = inc c (next i) ∧
      q i ≫ bd c (next i) = bd c i ≫ (D ⋙ suspensionFunctor ⋙ L).map (TelescopeSpec.step i))
    {D' : I₀ ⥤ ConvenientSpectrum.{0}} (t : Cocone D')
    (q' : ∀ i, rel t i ⟶ rel t (next i))
    (u : L.obj c.pt ⟶ L.obj t.pt)
    (r : ∀ i, rel c i ⟶ rel t i)
    (s : ∀ i, (D ⋙ suspensionFunctor ⋙ L).obj i ⟶ (D' ⋙ suspensionFunctor ⋙ L).obj i)
    (hr : ∀ i, inc c i ≫ r i = u ≫ inc t i)
    (hd : ∀ i, bd c i ≫ s i = r i ≫ bd t i)
    (hcomm : ∀ i, r i ≫ q' i = q i ≫ r (next i))
    {Z W : H} (v : Z ⟶ W)
    (x : ∀ i, rel c i ⟶ Z) (x' : ∀ i, rel t i ⟶ W)
    (y : ∀ i, (D ⋙ suspensionFunctor ⋙ L).obj i ⟶ Z)
    (y' : ∀ i, (D' ⋙ suspensionFunctor ⋙ L).obj i ⟶ W)
    (hy : ∀ i, bd c i ≫ y i = x i - q i ≫ x (next i))
    (hy' : ∀ i, bd t i ≫ y' i = x' i - q' i ≫ x' (next i))
    (he : ∀ i, inc c i ≫ x i ≫ v = u ≫ inc t i ≫ x' i) :
    ∃ a, TelescopeSpec.delta (D ⋙ suspensionFunctor ⋙ L) W a =
      fun i => y i ≫ v - s i ≫ y' i := by
  refine (delta_test c hc hs q hq (0 : L.obj c.pt ⟶ W)
    (fun i => x i ≫ v - r i ≫ x' i) ?_ (fun i => y i ≫ v - s i ≫ y' i) ?_).mp rfl
  · intro i
    rw [Preadditive.comp_sub,he,← Category.assoc (inc c i),hr,Category.assoc,sub_self]
  · intro i
    rw [Preadditive.comp_sub,← Category.assoc,hy,← Category.assoc (bd c i),hd,
      Category.assoc (r i),hy',Preadditive.sub_comp,Preadditive.comp_sub,
      ← Category.assoc (r i),hcomm,Preadditive.comp_sub,Category.assoc,Category.assoc]
    abel

theorem relative_delta
    (hc : Tel (D ⋙ L) (L.mapCocone c))
    (hs : Tel (D ⋙ suspensionFunctor ⋙ L) ((suspensionFunctor ⋙ L).mapCocone c))
    (q : ∀ i, rel c i ⟶ rel c (next i))
    (hq : ∀ i, inc c i ≫ q i = inc c (next i) ∧
      q i ≫ bd c (next i) = bd c i ≫ (D ⋙ suspensionFunctor ⋙ L).map (TelescopeSpec.step i))
    {Z : H} (e : L.obj c.pt ⟶ Z) (x : ∀ i, rel c i ⟶ Z)
    (hx : ∀ i, inc c i ≫ x i = e) :
    ∃ y : ∀ i, (D ⋙ suspensionFunctor ⋙ L).obj i ⟶ Z,
      (∀ i, bd c i ≫ y i = x i - q i ≫ x (next i)) ∧
      (e = 0 ↔ ∃ a, TelescopeSpec.delta (D ⋙ suspensionFunctor ⋙ L) Z a = y) := by
  let E := D ⋙ suspensionFunctor ⋙ L
  have h (i) : ∃ v : E.obj i ⟶ Z, bd c i ≫ v = x i - q i ≫ x (next i) := by
    apply (((Triangles.exactness p (c.ι.app i)).2.1 Z).1 _).mp
    change inc c i ≫ (x i - q i ≫ x (next i)) = 0
    rw [Preadditive.comp_sub,hx,← Category.assoc,(hq i).1,hx,sub_self]
  choose y hy using h
  exact ⟨y,hy,delta_test c hc hs q hq e x hx y hy⟩

theorem defect_natural {Q R : Base B} (u : ThomFunctorSpec.Over Q R) :
    M.arrow u ≫ defect M F w R = defect M F w Q ≫ M.arrow u := by
  unfold defect
  rw [← Category.assoc,Preadditive.comp_sub,left_natural,left_natural,
    ← Preadditive.sub_comp,Category.assoc,leftTransport_natural,Category.assoc]

theorem left_relative_test (cell : letI := B.tower.cw
    ∀ n : ℕ, Set.MapsTo P.f (skeleton P.X n) (skeleton B.Space n)) :
    let A := (construction F M w).toBinaryModel w
    letI := A.day.derivedTensor
    let t := (layers P).cone M
    let E := (layers P).diagram M ⋙ suspensionFunctor ⋙ L
    ∃ (q : ∀ i, rel t i ⟶ rel t (next i)) (x : ∀ i, rel t i ⟶ M.T P)
      (y : ∀ i, E.obj i ⟶ M.T P),
      (∀ i, inc t i ≫ q i = inc t (next i) ∧
        q i ≫ bd t (next i) = bd t i ≫ E.map (TelescopeSpec.step i)) ∧
      (∀ i, inc t i ≫ x i = defect M F w P) ∧
      (∀ i, bd t i ≫ y i = x i - q i ≫ x (next i)) ∧
      (A.ext (point B) P = leftExterior M F A.day.e w A.u P ↔
        ∃ a, TelescopeSpec.delta E (M.T P) a = y) := by
  let := (construction F M w).day.derivedTensor
  obtain ⟨q,hq⟩ := transitions ((layers P).cone M)
  obtain ⟨x,hx⟩ := lifts M F w P cell
  obtain ⟨y,hy,test⟩ := relative_delta ((layers P).cone M) ((layers P).telescope M)
    (suspended M (layers P)) q hq (defect M F w P) x hx
  refine ⟨q,x,y,hq,hx,hy,?_⟩
  rw [defect,Preadditive.sub_comp,sub_eq_zero,cancel_mono] at test
  exact (left_iff F M w P).symm.trans test

section
open JointGeometry.StableExcision.Specs StableConesSpec
open private cofiberBoundary_natural from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision
variable {U V U' V' U'' V'' : ConvenientSpectrum.{0}}
  {f : U ⟶ V} {g : U' ⟶ V'} {k : U'' ⟶ V''}

def onCone (a : U ⟶ U') (b : V ⟶ V') (h : f ≫ b = a ≫ g) :
    convenientMappingCofiber f ⟶ convenientMappingCofiber g :=
  letI := StableCones.reflectionIso f
  ⟨inv (reflection f) ≫ cofiberMap a.hom b.hom
    (show f.hom ≫ b.hom = a.hom ≫ g.hom from congrArg (fun t => t.hom) h) ≫ reflection g⟩

theorem onCone_fac (a : U ⟶ U') (b : V ⟶ V') (h : f ≫ b = a ≫ g) :
    reflection f ≫ (onCone a b h).hom =
      cofiberMap a.hom b.hom
        (show f.hom ≫ b.hom = a.hom ≫ g.hom from congrArg (fun t => t.hom) h) ≫ reflection g := by
  letI := StableCones.reflectionIso f
  exact IsIso.hom_inv_id_assoc (reflection f) _

theorem onCone_comp (a : U ⟶ U') (b : V ⟶ V') (h : f ≫ b = a ≫ g)
    (d : U' ⟶ U'') (e : V' ⟶ V'') (l : g ≫ e = d ≫ k) :
    onCone a b h ≫ onCone d e l =
      onCone (a ≫ d) (b ≫ e) (show f ≫ b ≫ e = (a ≫ d) ≫ k by
        rw [← Category.assoc,h,Category.assoc,l,Category.assoc]) := by
  letI := StableCones.reflectionIso f
  apply ObjectProperty.hom_ext _
  apply (cancel_epi (reflection f)).mp
  change reflection f ≫ (onCone a b h).hom ≫ (onCone d e l).hom = _
  rw [← Category.assoc,onCone_fac,Category.assoc,onCone_fac,onCone_fac,← Category.assoc]
  apply congrArg (fun z => z ≫ reflection k)
  apply SpectrumMap.ext
  intro n x
  refine Quot.inductionOn x ?_
  rintro (y | ⟨s,y⟩) <;> rfl

theorem onCone_inc (a : U ⟶ U') (b : V ⟶ V') (h : f ≫ b = a ≫ g) :
    convenientCofiberInclusion f ≫ onCone a b h = b ≫ convenientCofiberInclusion g := by
  apply ObjectProperty.hom_ext _
  change (cofiberInclusion f.hom ≫ reflection f) ≫ (onCone a b h).hom = _
  rw [Category.assoc,onCone_fac]
  exact SpectrumMap.ext fun _ _ => rfl

theorem onCone_bd (a : U ⟶ U') (b : V ⟶ V') (h : f ≫ b = a ≫ g) :
    onCone a b h ≫ convenientBoundary g = convenientBoundary f ≫ convenientSuspendedMap a := by
  letI := StableCones.reflectionIso f
  have hb {X Y : ConvenientSpectrum.{0}} (m : X ⟶ Y) :
      reflection m ≫ (convenientBoundary m).hom = cofiberBoundary m.hom :=
    spectrumReflectionDesc_fac _ (F := convenientSuspension X) _
  apply ObjectProperty.hom_ext _
  apply (cancel_epi (reflection f)).mp
  change reflection f ≫ (onCone a b h).hom ≫ (convenientBoundary g).hom =
    reflection f ≫ (convenientBoundary f).hom ≫ suspendedMap a.hom
  rw [← Category.assoc,onCone_fac,Category.assoc,hb,← Category.assoc,hb]
  exact (cofiberBoundary_natural _ _ _).symm
end

def advance (i : I₀) : rel c i ⟶ rel c (next i) :=
  L.map (onCone (D.map (TelescopeSpec.step i)) (𝟙 c.pt)
    (show c.ι.app i ≫ 𝟙 _ = D.map (TelescopeSpec.step i) ≫ c.ι.app (next i)
      by rw [Category.comp_id,c.w]))

theorem advance_spec (i : I₀) :
    inc c i ≫ advance c i = inc c (next i) ∧
    advance c i ≫ bd c (next i) =
      bd c i ≫ (D ⋙ suspensionFunctor ⋙ L).map (TelescopeSpec.step i) := by
  unfold inc bd advance
  constructor
  · rw [← L.map_comp,onCone_inc]
    exact congrArg L.map (Category.id_comp (convenientCofiberInclusion (c.ι.app (next i))))
  · rw [← L.map_comp,onCone_bd,L.map_comp]
    rfl

section
variable {D' : I₀ ⥤ ConvenientSpectrum.{0}} (t : Cocone D')
  (a : ∀ i, D.obj i ⟶ D'.obj i) (b : c.pt ⟶ t.pt)
  (h : ∀ i, c.ι.app i ≫ b = a i ≫ t.ι.app i)

def induced (i : I₀) : rel c i ⟶ rel t i :=
  L.map (onCone (a i) b (h i))

include h in
theorem induced_inc (i : I₀) :
    inc c i ≫ induced c t a b h i = L.map b ≫ inc t i := by
  unfold inc induced
  rw [← L.map_comp,onCone_inc,L.map_comp]

include h in
theorem induced_bd (i : I₀) :
    bd c i ≫ (suspensionFunctor ⋙ L).map (a i) = induced c t a b h i ≫ bd t i := by
  unfold bd induced
  rw [← L.map_comp,onCone_bd,L.map_comp]
  rfl

include h in
theorem induced_comm
    (ha : ∀ i, a i ≫ D'.map (TelescopeSpec.step i) =
      D.map (TelescopeSpec.step i) ≫ a (next i)) (i : I₀) :
    induced c t a b h i ≫ advance t i = advance c i ≫ induced c t a b h (next i) := by
  unfold induced advance
  rw [← L.map_comp,← L.map_comp,onCone_comp,onCone_comp]
  apply congrArg L.map
  have eq {U V U' V' : ConvenientSpectrum.{0}} {f : U ⟶ V} {g : U' ⟶ V'}
      {r r' : U ⟶ U'} {s s' : V ⟶ V'}
      {w : f ≫ s = r ≫ g} {w' : f ≫ s' = r' ≫ g}
      (e : r = r') (l : s = s') : onCone r s w = onCone r' s' w' := by
    subst r' s'
    rfl
  exact eq (ha i) ((Category.comp_id b).trans (Category.id_comp b).symm)
end

abbrev suspLayers := (layers P).diagram M ⋙ suspensionFunctor ⋙ L

structure Witness where
  x : ∀ i, rel ((layers P).cone M) i ⟶ M.T P
  y : ∀ i, (suspLayers M P).obj i ⟶ M.T P
  lift : ∀ i, inc ((layers P).cone M) i ≫ x i = defect M F w P
  diff : ∀ i, bd ((layers P).cone M) i ≫ y i =
    x i - advance ((layers P).cone M) i ≫ x (next i)

theorem witness_exists (cell : letI := B.tower.cw
    ∀ n : ℕ, Set.MapsTo P.f (skeleton P.X n) (skeleton B.Space n)) :
    Nonempty (Witness M F w P) := by
  obtain ⟨x,hx⟩ := lifts M F w P cell
  obtain ⟨y,hy,_⟩ := relative_delta ((layers P).cone M) ((layers P).telescope M)
    (suspended M (layers P)) (advance _) (advance_spec _) (defect M F w P) x hx
  exact ⟨⟨x,y,hx,hy⟩⟩

theorem witness_test (z : Witness M F w P) :
    let A := (construction F M w).toBinaryModel w
    letI := A.day.derivedTensor
    A.ext (point B) P = leftExterior M F A.day.e w A.u P ↔
      ∃ a, TelescopeSpec.delta (suspLayers M P) (M.T P) a = z.y := by
  let := (construction F M w).day.derivedTensor
  have test := delta_test ((layers P).cone M) ((layers P).telescope M)
    (suspended M (layers P)) (advance _) (advance_spec _) (defect M F w P)
    z.x z.lift z.y z.diff
  rw [defect,Preadditive.sub_comp,sub_eq_zero,cancel_mono] at test
  exact (left_iff F M w P).symm.trans test

variable {P} {Q : Base B} [CWStructure Q.X] (u : ThomFunctorSpec.Over P Q)
    (hu : ∀ n : ℕ, Set.MapsTo u.g (skeleton P.X n) (skeleton Q.X n))

def onLayer (i : I₀) : ThomFunctorSpec.Over ((layers P).stage i) ((layers Q).stage i) :=
  ⟨⟨fun x => ⟨u.g x.val,hu i.down x.property⟩,
    (u.g.continuous.comp continuous_subtype_val).subtype_mk _⟩,fun x => u.over x.val⟩

def suspLayerMap (i : I₀) : (suspLayers M P).obj i ⟶ (suspLayers M Q).obj i :=
  (suspensionFunctor ⋙ L).map (M.map (onLayer u hu i))

theorem layer_square (i : I₀) :
    ((layers P).cone M).ι.app i ≫ M.map u =
      M.map (onLayer u hu i) ≫ ((layers Q).cone M).ι.app i := by
  change M.map ((layers P).incl i) ≫ M.map u =
    M.map (onLayer u hu i) ≫ M.map ((layers Q).incl i)
  rw [← M.compose,← M.compose]
  rfl

theorem layer_step (i : I₀) :
    M.map (onLayer u hu i) ≫ ((layers Q).diagram M).map (TelescopeSpec.step i) =
      ((layers P).diagram M).map (TelescopeSpec.step i) ≫ M.map (onLayer u hu (next i)) := by
  change M.map (onLayer u hu i) ≫ M.map ((layers Q).step (leOfHom (TelescopeSpec.step i))) =
    M.map ((layers P).step (leOfHom (TelescopeSpec.step i))) ≫ M.map (onLayer u hu (next i))
  rw [← M.compose,← M.compose]
  rfl

theorem cellular_natural (z : Witness M F w P) (z' : Witness M F w Q) :
    ∃ a, TelescopeSpec.delta (suspLayers M P) (M.T Q) a =
      fun i => z.y i ≫ M.arrow u -
        suspLayerMap M u hu i ≫ z'.y i := by
  let c := (layers P).cone M
  let t := (layers Q).cone M
  let a := fun i => M.map (onLayer u hu i)
  have h := layer_square M u hu
  have ha := layer_step M u hu
  refine delta_natural c ((layers P).telescope M) (suspended M (layers P))
    (advance c) (advance_spec c) t (advance t) (M.arrow u) (induced c t a (M.map u) h)
    (fun i => (suspensionFunctor ⋙ L).map (a i)) (induced_inc c t a _ h)
    (induced_bd c t a _ h) (induced_comm c t a _ h ha) (M.arrow u)
    z.x z'.x z.y z'.y z.diff z'.diff ?_
  intro i
  rw [← Category.assoc,z.lift,z'.lift,defect_natural]

section
variable (v : ThomFunctorSpec.Over P P)
    (hv : ∀ n : ℕ, Set.MapsTo v.g (skeleton P.X n) (skeleton P.X n))

abbrev layerCone (P : Base B) [CWStructure P.X] := (layers P).cone M

def relativeAction (i : I₀) : rel (layerCone M P) i ⟶ rel (layerCone M P) i :=
  induced (layerCone M P) (layerCone M P) (fun j => M.map (onLayer v hv j))
    (M.map v) (layer_square M v hv) i

theorem action_inc (i : I₀) :
    inc (layerCone M P) i ≫ relativeAction M v hv i =
      M.arrow v ≫ inc (layerCone M P) i :=
  induced_inc _ _ _ _ (layer_square M v hv) i

theorem action_next (i : I₀) :
    relativeAction M v hv i ≫ advance (layerCone M P) i =
      advance (layerCone M P) i ≫ relativeAction M v hv (next i) :=
  induced_comm _ _ _ _ (layer_square M v hv) (layer_step M v hv) i

abbrev LiftGroup (P : Base B) [CWStructure P.X] (i : I₀) :=
  rel (layerCone M P) i ⟶ M.T P

def commutator (i : I₀) (x : LiftGroup M P i) : LiftGroup M P i :=
  x ≫ M.arrow v - relativeAction M v hv i ≫ x

/-- A criterion involving only the action of a cellular endomorphism on the
relative groups. The kernel tested here is the image of the boundary. -/
def Separates : Prop :=
  ∀ i, (∀ x : LiftGroup M P i, inc (layerCone M P) i ≫ x = 0 →
      ∃ y : LiftGroup M P i, inc (layerCone M P) i ≫ y = 0 ∧ commutator M v hv i y = x) ∧
    (∀ x : LiftGroup M P i, inc (layerCone M P) i ≫ x = 0 →
      commutator M v hv i x = 0 → x = 0)

theorem commutator_sub (i : I₀) (x y : LiftGroup M P i) :
    commutator M v hv i (x-y) = commutator M v hv i x - commutator M v hv i y := by
  unfold commutator
  rw [Preadditive.sub_comp,Preadditive.comp_sub]
  abel

theorem left_of_action (cell : letI := B.tower.cw
    ∀ n : ℕ, Set.MapsTo P.f (skeleton P.X n) (skeleton B.Space n))
    (sep : Separates M v hv) :
    let A := (construction F M w).toBinaryModel w
    letI := A.day.derivedTensor
    A.ext (point B) P = leftExterior M F A.day.e w A.u P := by
  let := (construction F M w).day.derivedTensor
  let t := layerCone M P
  obtain ⟨x,hx⟩ := lifts M F w P cell
  have ex (i) : ∃ y : LiftGroup M P i, inc t i ≫ y = defect M F w P ∧
      commutator M v hv i y = 0 := by
    have h : inc t i ≫ commutator M v hv i (x i) = 0 := by
      unfold commutator
      rw [Preadditive.comp_sub,← Category.assoc,hx,← Category.assoc,action_inc,
        Category.assoc,hx,defect_natural,sub_self]
    obtain ⟨a,ha,ea⟩ := (sep i).1 _ h
    refine ⟨x i - a,?_,?_⟩
    · rw [Preadditive.comp_sub,hx,ha,sub_zero]
    · rw [commutator_sub,ea,sub_self]
  choose y hy cy using ex
  have compat (i) : advance t i ≫ y (next i) = y i := by
    apply sub_eq_zero.mp
    apply (sep i).2
    · rw [Preadditive.comp_sub,← Category.assoc,(advance_spec t i).1,hy,hy,sub_self]
    · rw [commutator_sub,cy,sub_zero]
      have h := sub_eq_zero.mp (cy (next i))
      unfold commutator
      rw [Category.assoc,h,← Category.assoc (relativeAction M v hv i),action_next,Category.assoc,sub_self]
  have h := relative_vanish t ((layers P).telescope M) (suspended M (layers P))
    (advance t) (advance_spec t) y compat
  have e : defect M F w P = 0 := by rw [← hy ⟨0⟩,h,comp_zero]
  rw [defect,Preadditive.sub_comp,sub_eq_zero,cancel_mono] at e
  exact (left_iff F M w P).mp e

end

namespace Network
open Set

/-- Each object may carry its own choice of CW structure. -/
structure Object (B : BU) where
  base : Base B
  cw : CWStructure base.X
  cell : letI := cw
         letI := B.tower.cw
         ∀ n : ℕ, MapsTo base.f (skeleton base.X n) (skeleton B.Space n)

attribute [instance] Object.cw

structure Arrow (X Y : Object B) where
  mor : ThomFunctorSpec.Over X.base Y.base
  cell : ∀ n : ℕ, MapsTo mor.g (skeleton X.base.X n) (skeleton Y.base.X n)

variable {X Y : Object B}

def seq (X : Object B) : ℕ ⥤ H :=
  CategoryTheory.Functor.ofSequence (X := fun n => rel (layerCone M X.base) ⟨n⟩)
    (fun n => advance (layerCone M X.base) ⟨n⟩)

def coneMap (u : Arrow X Y) (n : ℕ) :
    (seq M X).obj n ⟶ (seq M Y).obj n :=
  induced _ _ _ _ (layer_square M u.mor u.cell) ⟨n⟩

theorem cone_inc (u : Arrow X Y) (n : ℕ) :
    inc (layerCone M X.base) ⟨n⟩ ≫ coneMap M u n =
      M.arrow u.mor ≫ inc (layerCone M Y.base) ⟨n⟩ :=
  induced_inc _ _ _ _ (layer_square M u.mor u.cell) ⟨n⟩

theorem seq_step (X : Object B) (n : ℕ) :
    (seq M X).map (homOfLE (Nat.le_succ n)) = advance (layerCone M X.base) ⟨n⟩ :=
  CategoryTheory.Functor.ofSequence_map_homOfLE_succ _ n

theorem seq_inc (X : Object B) {i j : ℕ} (h : i ≤ j) :
    inc (layerCone M X.base) ⟨i⟩ ≫ (seq M X).map (homOfLE h) =
      inc (layerCone M X.base) ⟨j⟩ := by
  induction j,h using Nat.le_induction with
  | base => rw [Subsingleton.elim (homOfLE _) (𝟙 i),(seq M X).map_id]; exact Category.comp_id _
  | succ j hj ih =>
    rw [show homOfLE (Nat.le.step hj) = homOfLE hj ≫ homOfLE (Nat.le_succ j)
      from Subsingleton.elim _ _,Functor.map_comp,← Category.assoc,ih,seq_step]
    exact (advance_spec _ _).1

theorem seq_comm (u : Arrow X Y) {i j : ℕ} (h : i ≤ j) :
    coneMap M u i ≫ (seq M Y).map (homOfLE h) =
      (seq M X).map (homOfLE h) ≫ coneMap M u j := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show homOfLE (Nat.le.step hj) = homOfLE hj ≫ homOfLE (Nat.le_succ j)
      from Subsingleton.elim _ _,Functor.map_comp,Functor.map_comp,← Category.assoc,
      ih,Category.assoc,Category.assoc,seq_step,seq_step]
    exact congrArg (fun z => (seq M X).map (homOfLE hj) ≫ z)
      (induced_comm _ _ _ _ (layer_square M u.mor u.cell) (layer_step M u.mor u.cell) ⟨j⟩)

universe v
variable {J : Type v} (G : J → Object B)
abbrev Values (i : ℕ) := ∀ a : J, (seq M (G a)).obj i ⟶ M.T (G a).base

def Coherent {i} (x : Values M G i) : Prop :=
  ∀ a b (u : Arrow (G a) (G b)),
    x a ≫ M.arrow u.mor = coneMap M u i ≫ x b

def Null {i} (x : Values M G i) : Prop :=
  ∀ a, inc (layerCone M (G a).base) ⟨i⟩ ≫ x a = 0

def Lifts {i} (x : Values M G i) : Prop :=
  ∀ a, inc (layerCone M (G a).base) ⟨i⟩ ≫ x a = defect M F w (G a).base

def restrict {i j} (h : i ≤ j) (x : Values M G j) : Values M G i :=
  fun a => (seq M (G a)).map (homOfLE h) ≫ x a

theorem restrict_coherent {i j} (h : i ≤ j) {x : Values M G j} (hx : Coherent M G x) :
    Coherent M G (restrict M G h x) := by
  intro a b u
  unfold restrict
  rw [Category.assoc,hx a b u,← Category.assoc (coneMap M u i),seq_comm,Category.assoc]

theorem restrict_lifts {i j} (h : i ≤ j) {x : Values M G j} (hx : Lifts M F w G x) :
    Lifts M F w G (restrict M G h x) := by
  intro a
  unfold restrict
  rw [← Category.assoc,seq_inc,hx]

theorem restrict_null {i j} (h : i ≤ j) {x : Values M G j} (hx : Null M G x) :
    Null M G (restrict M G h x) := by
  intro a
  unfold restrict
  rw [← Category.assoc,seq_inc,hx]

variable (a : J)

def StabilizesAt : Prop :=
  ∀ i : ℕ, ∃ j, ∃ h : i ≤ j, ∀ k (e : j ≤ k) (x : Values M G j),
    Coherent M G x → Null M G x →
    ∃ z : Values M G k, Coherent M G z ∧ Null M G z ∧
      restrict M G (h.trans e) z a = restrict M G h x a

def Realized (i : ℕ) (x : (seq M (G a)).obj i ⟶ M.T (G a).base) : Prop :=
  ∀ j (h : i ≤ j), ∃ y : Values M G j, Coherent M G y ∧ Lifts M F w G y ∧
    restrict M G h y a = x

theorem restrict_twice {i j k : ℕ} (h : i ≤ j) (e : j ≤ k) (x : Values M G k) :
    restrict M G h (restrict M G e x) = restrict M G (h.trans e) x := by
  funext b
  unfold restrict
  rw [← Category.assoc,← Functor.map_comp]
  rfl

theorem extend (s : StabilizesAt M G a)
    (ex : ∀ n, ∃ x : Values M G n, Coherent M G x ∧ Lifts M F w G x) (i : ℕ) :
    ∃ j, ∃ h : i ≤ j, ∀ x : Values M G j, Coherent M G x → Lifts M F w G x →
      Realized M F w G a i (restrict M G h x a) := by
  obtain ⟨j,h,hj⟩ := s i
  refine ⟨j,h,?_⟩
  intro x cx lx k l
  rcases le_total k j with e|e
  · exact ⟨_,restrict_coherent M G e cx,restrict_lifts M F w G e lx,
      congrFun (restrict_twice M G l e x) a⟩
  obtain ⟨y,cy,ly⟩ := ex k
  let d : Values M G j := x - restrict M G e y
  have cd : Coherent M G d := by
    intro b c u
    dsimp only [d,Pi.sub_apply]
    rw [Preadditive.sub_comp,Preadditive.comp_sub,cx b c u,
      restrict_coherent M G e cy b c u]
  have nd : Null M G d := by
    intro b
    dsimp only [d,Pi.sub_apply]
    rw [Preadditive.comp_sub,lx b,restrict_lifts M F w G e ly b,sub_self]
  obtain ⟨z,cz,nz,ez⟩ := hj k e d cd nd
  refine ⟨z+y,?_,?_,?_⟩
  · intro b c u
    rw [Pi.add_apply,Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add,cz b c u,cy b c u]
  · intro b
    rw [Pi.add_apply,Preadditive.comp_add,nz b,ly b,zero_add]
  · have ad : restrict M G l (z+y) a = restrict M G l z a + restrict M G l y a :=
      by simp only [restrict,Pi.add_apply,Preadditive.comp_add]
    have sd : restrict M G h d a =
        restrict M G h x a - restrict M G h (restrict M G e y) a := by
      simp only [restrict,d,Pi.sub_apply,Preadditive.comp_sub]
    rw [ad,ez,sd,restrict_twice,sub_add_cancel]

theorem left_of_stabilizes (s : StabilizesAt M G a)
    (ex : ∀ n, ∃ x : Values M G n, Coherent M G x ∧ Lifts M F w G x) :
    let A := (construction F M w).toBinaryModel w
    letI := A.day.derivedTensor
    A.ext (point B) (G a).base = leftExterior M F A.day.e w A.u (G a).base := by
  let := (construction F M w).day.derivedTensor
  let R (i : ℕ) := {x // Realized M F w G a i x}
  obtain ⟨j,h,hj⟩ := extend M F w G a s ex 0
  obtain ⟨x,cx,lx⟩ := ex j
  let r : R 0 := ⟨_,hj x cx lx⟩
  have lift (i : ℕ) (y : R i) : ∃ z : R (i+1),
      (seq M (G a)).map (homOfLE (Nat.le_succ i)) ≫ z.val = y.val := by
    obtain ⟨k,hk,ek⟩ := extend M F w G a s ex (i+1)
    obtain ⟨b,cb,lb,hb⟩ := y.property k (Nat.le_of_succ_le hk)
    exact ⟨⟨_,ek b cb lb⟩,(congrFun (restrict_twice M G (Nat.le_succ i) hk b) a).trans hb⟩
  choose f hf using lift
  let y : ∀ i, R i := Nat.rec r f
  have hy := relative_vanish (layerCone M (G a).base) ((layers (G a).base).telescope M)
    (suspended M (layers (G a).base)) (advance _) (advance_spec _)
    (fun i => (y i.down).val) (fun i => by
      have hh := hf i.down (y i.down)
      rw [seq_step] at hh
      exact hh)
  have e : defect M F w (G a).base = 0 := by
    have eq : restrict M G h x a = 0 := hy ⟨0⟩
    rw [← restrict_lifts M F w G h lx a,eq,comp_zero]
  rw [defect,Preadditive.sub_comp,sub_eq_zero,cancel_mono] at e
  exact (left_iff F M w _).mp e

theorem individual (n : ℕ) : ∃ x : Values M G n, Lifts M F w G x := by
  choose x hx using fun b => lifts M F w (G b).base (G b).cell
  exact ⟨fun b => x b ⟨n⟩,fun b => hx b ⟨n⟩⟩

def projected {i j : ℕ} (h : i ≤ j) : Set ((seq M (G a)).obj i ⟶ M.T (G a).base) :=
  {x | ∃ z : Values M G j, Coherent M G z ∧ Null M G z ∧ restrict M G h z a = x}

theorem projected_mono {i j k : ℕ} (h : i ≤ j) (e : j ≤ k) :
    projected M G a (h.trans e) ⊆ projected M G a h := by
  rintro _ ⟨x,cx,nx,rfl⟩
  exact ⟨_,restrict_coherent M G e cx,restrict_null M G e nx,
    congrFun (restrict_twice M G h e x) a⟩

theorem stabilization_failure (bad : ¬ StabilizesAt M G a) :
    ∃ i : ℕ, ∀ j (h : i ≤ j), ∃ k, ∃ e : j ≤ k,
      projected M G a (h.trans e) ⊂ projected M G a h := by
  unfold StabilizesAt at bad
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  refine ⟨i,?_⟩
  intro j h
  obtain ⟨k,e,x,cx,nx,hx⟩ := hi j h
  refine ⟨k,e,projected_mono M G a h e,?_⟩
  intro sub
  obtain ⟨z,cz,nz,hz⟩ := sub (show restrict M G h x a ∈ projected M G a h from ⟨x,cx,nx,rfl⟩)
  exact hx z cz nz hz

/-- The discrepancy along an arrow, before passing to a quotient. -/
def gap {i : ℕ} (x : Values M G i) {b c : J} (u : Arrow (G b) (G c)) :
    (seq M (G b)).obj i ⟶ M.T (G c).base :=
  x b ≫ M.arrow u.mor - coneMap M u i ≫ x c

theorem gap_null {i : ℕ} (x : Values M G i) (hx : Lifts M F w G x)
    {b c : J} (u : Arrow (G b) (G c)) :
    inc (layerCone M (G b).base) ⟨i⟩ ≫ gap M G x u = 0 := by
  rw [gap,Preadditive.comp_sub,← Category.assoc,hx,← Category.assoc,cone_inc,
    Category.assoc,hx,defect_natural,sub_self]

theorem gap_restrict {i j : ℕ} (h : i ≤ j) (x : Values M G j)
    {b c : J} (u : Arrow (G b) (G c)) :
    gap M G (restrict M G h x) u =
      (seq M (G b)).map (homOfLE h) ≫ gap M G x u := by
  unfold gap restrict
  rw [Category.assoc,← Category.assoc (coneMap M u i),seq_comm,Category.assoc,
    Preadditive.comp_sub]

/-- Failure entails either an arrow discrepancy that persists from every
later stage, or a descending chain among restrictions of *natural*
families in the boundary kernels, observed just at the selected base. -/
theorem failure_alternative
    (failure : let A := (construction F M w).toBinaryModel w
               letI := A.day.derivedTensor
               A.ext (point B) (G a).base ≠ leftExterior M F A.day.e w A.u (G a).base) :
    (∃ i : ℕ, ∀ j (h : i ≤ j) (x : Values M G j), Lifts M F w G x →
      ∀ y : Values M G i, Null M G y →
      ∃ b c, ∃ u : Arrow (G b) (G c),
        (seq M (G b)).map (homOfLE h) ≫ gap M G x u ≠ gap M G y u) ∨
    (∃ i : ℕ, ∀ j (h : i ≤ j), ∃ k, ∃ e : j ≤ k,
      projected M G a (h.trans e) ⊂ projected M G a h) := by
  by_cases s : StabilizesAt M G a
  · left
    have no : ¬ ∀ n, ∃ x : Values M G n, Coherent M G x ∧ Lifts M F w G x :=
      fun ex => failure (left_of_stabilizes M F w G a s ex)
    obtain ⟨i,hi⟩ := not_forall.mp no
    refine ⟨i,?_⟩
    intro j h x lx y ny
    by_contra! he
    apply hi
    refine ⟨restrict M G h x - y,?_,?_⟩
    · intro b c u
      have eq := he b c u
      rw [← gap_restrict] at eq
      unfold gap at eq
      rw [Pi.sub_apply,Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,
        sub_eq_iff_eq_add.mp eq]
      abel
    · intro b
      rw [Pi.sub_apply,Preadditive.comp_sub,restrict_lifts M F w G h lx b,ny,sub_zero]
  · exact Or.inr (stabilization_failure M G a s)


variable {Z : Object B}

def Arrow.comp (u : Arrow X Y) (v : Arrow Y Z) : Arrow X Z :=
  ⟨u.mor.thenMap v.mor,fun n _ hx => v.cell n (u.cell n hx)⟩

theorem cone_comp (u : Arrow X Y) (v : Arrow Y Z) (i : ℕ) :
    coneMap M (u.comp v) i = coneMap M u i ≫ coneMap M v i := by
  unfold coneMap induced
  rw [← L.map_comp,onCone_comp]
  apply congrArg L.map
  have congrSquare {U V U' V' : ConvenientSpectrum.{0}} {f : U ⟶ V} {g : U' ⟶ V'}
      {r r' : U ⟶ U'} {s s' : V ⟶ V'}
      {k : f ≫ s = r ≫ g} {k' : f ≫ s' = r' ≫ g}
      (e : r = r') (l : s = s') : onCone r s k = onCone r' s' k' := by
    subst r' s'
    rfl
  apply congrSquare
  · rw [← M.compose]
    rfl
  · exact M.compose u.mor v.mor

theorem gap_comp {i : ℕ} (x : Values M G i) {b c d : J}
    (u : Arrow (G b) (G c)) (v : Arrow (G c) (G d)) :
    gap M G x (u.comp v) =
      gap M G x u ≫ M.arrow v.mor + coneMap M u i ≫ gap M G x v := by
  have e : M.arrow (u.comp v).mor = M.arrow u.mor ≫ M.arrow v.mor := by
    unfold Realization.arrow
    rw [← L.map_comp,← M.compose]
    rfl
  unfold gap
  rw [cone_comp,e,Preadditive.sub_comp,Preadditive.comp_sub]
  simp only [Category.assoc]
  abel


/-- A condition on the relative groups alone, independent of the product. -/
def InnerAt (i : ℕ) : Prop :=
  ∀ d : ∀ b c, Arrow (G b) (G c) → ((seq M (G b)).obj i ⟶ M.T (G c).base),
    (∀ b c u, inc (layerCone M (G b).base) ⟨i⟩ ≫ d b c u = 0) →
    (∀ b c e (u : Arrow (G b) (G c)) (v : Arrow (G c) (G e)),
      d b e (u.comp v) = d b c u ≫ M.arrow v.mor + coneMap M u i ≫ d c e v) →
    ∃ y : Values M G i, Null M G y ∧ ∀ b c u, d b c u = gap M G y (b := b) (c := c) u

theorem left_of_inner (inner : ∀ i, ∃ j, i ≤ j ∧ InnerAt M G j)
    (s : StabilizesAt M G a) :
    let A := (construction F M w).toBinaryModel w
    letI := A.day.derivedTensor
    A.ext (point B) (G a).base = leftExterior M F A.day.e w A.u (G a).base := by
  let := (construction F M w).day.derivedTensor
  by_contra failure
  rcases failure_alternative M F w G a failure with ⟨i,hi⟩ | ⟨i,hi⟩
  · obtain ⟨j,h,hj⟩ := inner i
    obtain ⟨x,lx⟩ := individual M F w G j
    obtain ⟨y,ny,eq⟩ := hj (fun b c u => gap M G x (b := b) (c := c) u)
      (fun _ _ u => gap_null M F w G x lx u) (fun _ _ _ u v => gap_comp M G x u v)
    obtain ⟨b,c,u,hne⟩ := hi j h x lx _ (restrict_null M G h ny)
    apply hne
    rw [gap_restrict,eq b c u]
  · obtain ⟨j,h,e⟩ := s i
    obtain ⟨k,l,_,hne⟩ := hi j h
    apply hne
    rintro _ ⟨x,cx,nx,rfl⟩
    exact e k l x cx nx


def connectedFamily (B : BU) : {U : Object B // PathConnectedSpace U.base.X} → Object B :=
  Subtype.val

/-- Compatibility at the selected object suffices for the fixed left unit. -/
theorem compatible_unit (a : {U : Object B // PathConnectedSpace U.base.X})
    (x : ∀ i : ℕ, Values M (connectedFamily B) i)
    (hx : ∀ i, Lifts M F w (connectedFamily B) (x i))
    (step : ∀ i, restrict M (connectedFamily B) (Nat.le_succ i) (x (i+1)) a = x i a) :
    let G := connectedFamily B
    let A := (construction F M w).toBinaryModel w
    letI := A.day.derivedTensor
    A.ext (point B) (G a).base = leftExterior M F A.day.e w A.u (G a).base := by
  let G := connectedFamily B
  let := (construction F M w).day.derivedTensor
  have hz := relative_vanish (layerCone M (G a).base) ((layers (G a).base).telescope M)
    (suspended M (layers (G a).base)) (advance _) (advance_spec _)
    (fun i => x i.down a) (fun i => by
      have hh := step i.down
      rw [restrict, seq_step] at hh
      exact hh)
  have e : defect M F w (G a).base = 0 := by
    have eq : x 0 a = 0 := hz ⟨0⟩
    rw [← hx 0 a, eq, comp_zero]
  rw [defect, Preadditive.sub_comp, sub_eq_zero, cancel_mono] at e
  exact (left_iff F M w _).mp e

end Network
end RelativeTower
end IndexGeometry.TOP05.ThomFunctor.Exterior
