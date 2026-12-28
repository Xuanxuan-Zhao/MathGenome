import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameCone
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BObEdges
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellQuotients
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_8
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.Bundles.FrameNatural.ConeGeometry
open CategoryTheory P202Specs.SingularChains JointTopology.Homotopy
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 250000

namespace Faces
open DiskSpec DiskProduct P202Specs.AlexanderWhitney
open scoped TensorProduct
open private act act_comp bd_act cross_end cross_act act_id from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

def first (m : ℕ) (s : unitInterval) : (cube m).space ⟶ (cube (m+1)).space :=
  TopCat.ofHom ⟨fun t => Fin.cons s t, by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact continuous_const
    · simp only [Fin.cons_succ]; exact continuous_apply _⟩

abbrev box (m : ℕ) := boxChain ℤ m
abbrev edgeChain := Finsupp.single edge (1 : ℤ)
abbrev bd (m : ℕ) : Chains ℤ (cube (m+1)).space m :=
  P202Specs.SingularChains.boundary ℤ ℤ (cube (m+1)).space m (box (m+1))

set_option maxHeartbeats 1000000 in
lemma step (m : ℕ) :
    bd (m+1) = act ℤ (joinCube (m+1) 1).map (m+1) (cross ℤ (bd m) edgeChain) +
    (-1 : ℤ)^(m+1) • (act ℤ (putLast (m+1) 1) (m+1) (box (m+1)) -
      act ℤ (putLast (m+1) 0) (m+1) (box (m+1))) := by
  have h := P202.EilenbergZilber.boundary_shuffle_positive ℤ (cube (m+1)).space
    (cube 1).space m 0 (box (m+1)) edgeChain
  rw [show P202Specs.SingularChains.boundary ℤ ℤ (cube 1).space 0 edgeChain =
    DiskSpec.endpoint ℤ 1 - DiskSpec.endpoint ℤ 0 from interval ℤ] at h
  have h' : P202Specs.SingularChains.boundary ℤ ℤ
      (productSpace (cube (m+1)).space (cube 1).space) (m+1)
      (cross ℤ (box (m+1)) edgeChain) =
      cross ℤ (bd m) edgeChain + (-1 : ℤ)^(m+1) •
        cross ℤ (box (m+1)) (DiskSpec.endpoint ℤ 1 - DiskSpec.endpoint ℤ 0) := h
  refine (bd_act ℤ (joinCube (m+1) 1).map (m+1) (cross ℤ (box (m+1)) edgeChain)).trans ?_
  erw [h',map_add,map_zsmul,← cross_end ℤ (box (m+1)) 1,← cross_end ℤ (box (m+1)) 0]
  unfold cross
  rw [TensorProduct.tmul_sub,map_sub,map_sub]

lemma start :
    bd 0 = act ℤ (first 0 1) 0 (box 0) - act ℤ (first 0 0) 0 (box 0) := by
  have h := P202.EilenbergZilber.boundary_shuffle_zero_left ℤ (cube 0).space
    (cube 1).space 0 (box 0) (Finsupp.single edge 1)
  rw [interval ℤ] at h
  have e (s : unitInterval) : first 0 s = putLast 0 s := by
    ext z
    change (Fin.cons s z : Fin 1 → unitInterval) = Fin.append z (fun _ : Fin 1 => s)
    funext i
    fin_cases i
    rfl
  refine (bd_act ℤ (joinCube 0 1).map 0 (cross ℤ (box 0) edgeChain)).trans ?_
  have h' : P202Specs.SingularChains.boundary ℤ ℤ (productSpace (cube 0).space (cube 1).space) 0 (cross ℤ (box 0) edgeChain) = cross ℤ (box 0) (DiskSpec.endpoint ℤ 1 - DiskSpec.endpoint ℤ 0) := h
  erw [h',e,e,← cross_end ℤ (box 0) 1,← cross_end ℤ (box 0) 0]
  unfold cross
  rw [TensorProduct.tmul_sub,map_sub,map_sub]

def Side {m : ℕ} (a : Cube (m+1)) := ∃ i : Fin m, a i.succ = 0 ∨ a i.succ = 1

lemma append_side {m : ℕ} {a : Cube (m+1)} (ha : Side a) (b : Cube 1) :
    Side (m := m+1) (Fin.append a b) := by
  obtain ⟨i,hi⟩ := ha
  refine ⟨i.castSucc,?_⟩
  rw [show i.castSucc.succ = Fin.castAdd 1 i.succ from rfl,Fin.append_left]
  exact hi

lemma cap_side (m : ℕ) (a : Cube (m+1)) (s : unitInterval) (hs : s = 0 ∨ s = 1) :
    Side (m := m+1) (putLast (m+1) s a) :=
  ⟨Fin.last m,by rw [show (Fin.last m).succ = Fin.last (m+1) from rfl,put_last]; exact hs⟩

lemma cap_zero (m : ℕ) (a : Cube (m+1)) (s : unitInterval) :
    putLast (m+1) s a 0 = a 0 := put_first a 0 s

/-- The outer radial face comes with coefficient +1 in every dimension. -/
lemma radial (m : ℕ) {Y : TopCat.{0}} (f : (cube (m+1)).space ⟶ Y)
    (hf : ∀ a b : Cube (m+1), a 0 = b 0 → Side a → Side b → f a = f b) :
    act ℤ f m (bd m) = act ℤ (first m 1 ≫ f) m (box m) -
      act ℤ (first m 0 ≫ f) m (box m) := by
  induction m generalizing Y with
  | zero => rw [start,map_sub,act_comp,act_comp]
  | succ m ih =>
    have caps : putLast (m+1) 1 ≫ f = putLast (m+1) 0 ≫ f := by
      ext a
      exact hf _ _ ((cap_zero m a 1).trans (cap_zero m a 0).symm)
        (cap_side m a 1 (.inr rfl)) (cap_side m a 0 (.inl rfl))
    rw [step,map_add,map_zsmul,map_sub,act_comp,act_comp,act_comp,caps,sub_self,smul_zero,add_zero]
    let : LocallyCompactSpace (cube 1).space := inferInstanceAs (LocallyCompactSpace (Fin 1 → unitInterval))
    let T := TopCat.of C((cube 1).space,Y)
    let g : (cube (m+1)).space ⟶ T := TopCat.ofHom
      (ContinuousMap.curry ((joinCube (m+1) 1).map ≫ f).hom)
    let ev : productSpace T (cube 1).space ⟶ Y :=
      TopCat.ofHom ⟨fun z : C((cube 1).space,Y) × (cube 1).space => z.1 z.2,continuous_eval⟩
    have hg : ∀ a b : Cube (m+1), a 0 = b 0 → Side a → Side b → g a = g b := by
      intro a b hab ha hb
      apply ContinuousMap.ext
      intro z
      exact hf (Fin.append a z) (Fin.append b z)
        ((Fin.append_left a z 0).trans (hab.trans (Fin.append_left b z 0).symm))
        (append_side ha z) (append_side hb z)
    have e : (joinCube (m+1) 1).map ≫ f = productMap g (𝟙 (cube 1).space) ≫ ev := rfl
    have eq (s : unitInterval) : productMap (first m s ≫ g) (𝟙 (cube 1).space) ≫ ev =
        (joinCube m 1).map ≫ first (m+1) s ≫ f := by
      ext z
      change f (Fin.append (Fin.cons s z.1) z.2) = f (Fin.cons s (Fin.append z.1 z.2))
      rw [Fin.append_cons]
      rfl
    have cr := cross_act ℤ g (𝟙 (cube 1).space) (bd m) edgeChain
    rw [act_id,ih g hg] at cr
    rw [e,← act_comp]
    refine (congrArg (act ℤ ev (m+1)) cr).trans ?_
    have h (s : unitInterval) :
        act ℤ ev (m+1) (cross ℤ (act ℤ (first m s ≫ g) m (box m)) edgeChain) =
        act ℤ (first (m+1) s ≫ f) (m+1) (box (m+1)) := by
      have u := cross_act ℤ (first m s ≫ g) (𝟙 (cube 1).space) (box m) edgeChain
      rw [act_id] at u
      rw [← u,act_comp,eq,← act_comp]
      rfl
    rw [← h,← h]
    unfold cross
    rw [TensorProduct.sub_tmul,map_sub,map_sub]

def pt (m : ℕ) : (cube m).space ⟶ TopCat.of Unit :=
  TopCat.ofHom (ContinuousMap.const _ ())

lemma point_bd (c : Chains ℤ (TopCat.of Unit) 2)
    (h : P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of Unit) 1 c = 0) : c = 0 := by
  let s := (simplexEquiv (TopCat.of Unit) 2).symm (ContinuousMap.const _ ())
  let t := (simplexEquiv (TopCat.of Unit) 1).symm (ContinuousMap.const _ ())
  have unique {k : ℕ} (a b : Simplex (TopCat.of Unit) k) : a = b := by
    apply (simplexEquiv _ _).injective
    exact ContinuousMap.ext fun _ => Subsingleton.elim _ _
  have eq : c = Finsupp.single s (c s) := by
    ext a
    rw [unique a s,Finsupp.single_eq_same]
  rw [eq,P202.SingularChains.boundary_single,Fin.sum_univ_three] at h
  have hf (i : Fin 3) : face i s = t := unique _ _
  simp [hf] at h
  rw [eq,Finsupp.single_eq_zero.mp h,Finsupp.single_zero]

lemma kill (m : ℕ) : act ℤ (pt (m+2)) (m+2) (box (m+2)) = 0 := by
  induction m with
  | zero =>
    apply point_bd
    rw [bd_act]
    have e : first 1 1 ≫ pt 2 = first 1 0 ≫ pt 2 := rfl
    exact (radial 1 (pt 2) (fun _ _ _ _ _ => rfl)).trans (by rw [e,sub_self])
  | succ m ih =>
    let f : productSpace (TopCat.of Unit) (cube 1).space ⟶ TopCat.of Unit :=
      TopCat.ofHom (ContinuousMap.const _ ())
    have e : (joinCube (m+2) 1).map ≫ pt (m+3) =
        productMap (pt (m+2)) (𝟙 (cube 1).space) ≫ f := rfl
    change act ℤ (pt (m+3)) (m+3)
      (act ℤ (joinCube (m+2) 1).map (m+3) (cross ℤ (p := m+2) (q := 1) (box (m+2)) edgeChain)) = 0
    have cr := cross_act ℤ (pt (m+2)) (𝟙 (cube 1).space) (box (m+2)) edgeChain
    rw [ih] at cr
    rw [act_comp,e,← act_comp]
    refine (congrArg (act ℤ f (m+3)) cr).trans ?_
    simp [cross]

lemma kill_const (m : ℕ) {Y : TopCat.{0}} (y : Y) :
    act ℤ (TopCat.ofHom (ContinuousMap.const (cube (m+2)).space y) :
      (cube (m+2)).space ⟶ Y) (m+2) (box (m+2)) = 0 := by
  let f : TopCat.of Unit ⟶ Y := TopCat.ofHom (ContinuousMap.const _ y)
  change act ℤ (pt (m+2) ≫ f) _ _ = 0
  rw [← act_comp,kill,map_zero]
open P202Specs.SpheresDisks (diskPair)
open P202.Cellular
def ray {m : ℕ} (Q : HObChange.Spec.Orientation m) :
    (cube (m+1)).space ⟶ (diskPair (m+1)).space := TopCat.ofHom (cone Q.q)

def rimMap {m : ℕ} (Q : HObChange.Spec.Orientation m) :
    (cube m).space ⟶ (diskPair (m+1)).sub :=
  TopCat.ofHom ⟨fun t => ⟨boundaryInclusion _ (Q.q t), mem_sphere_zero_iff_norm.mp
    (Q.q t).property⟩, (continuous_subtype_val.comp Q.q.continuous).subtype_mk _ |>.subtype_mk _⟩

lemma cone_boundary (m : ℕ) (Q : HObChange.Spec.Orientation (m+2)) :
    P202Specs.SingularChains.boundary ℤ ℤ (diskPair (m+3)).space (m+2)
        (act ℤ (ray Q) (m+3) (box (m+3))) =
      act ℤ (diskPair (m+3)).inclusion (m+2) (act ℤ (rimMap Q) (m+2) (box (m+2))) := by
  have side : ∀ a b : Cube (m+3), a 0 = b 0 → Side a → Side b → ray Q a = ray Q b := by
    intro a b h ha hb
    apply Subtype.ext
    change (a 0).val • (Q.q (fun i => a i.succ)).val =
      (b 0).val • (Q.q (fun i => b i.succ)).val
    rw [h,(Q.boundary _).mpr ha,(Q.boundary _).mpr hb]
  have top : first (m+2) 1 ≫ ray Q = rimMap Q ≫ (diskPair (m+3)).inclusion := by
    ext t
    apply Subtype.ext
    change ((Fin.cons (n := m+2) (α := fun _ => unitInterval) (1 : unitInterval) t) 0).val •
      (Q.q (fun i => Fin.cons (n := m+2) (α := fun _ => unitInterval) (1 : unitInterval) t i.succ)).val = (Q.q t).val
    simp
  let y : (diskPair (m+3)).space := ⟨0,by simp⟩
  have bottom : first (m+2) 0 ≫ ray Q = TopCat.ofHom (ContinuousMap.const (cube (m+2)).space y) := by
    ext t
    apply Subtype.ext
    change ((Fin.cons (n := m+2) (α := fun _ => unitInterval) (0 : unitInterval) t) 0).val •
      (Q.q (fun i => Fin.cons (n := m+2) (α := fun _ => unitInterval) (0 : unitInterval) t i.succ)).val = (0 : DiskSpec.E (m+3))
    simp
  exact (bd_act ℤ (ray Q) (m+2) (box (m+3))).trans ((radial _ _ side).trans (by
    rw [top,bottom,act_comp]
    exact sub_eq_self.mpr (kill_const m (Y := (diskPair (m+3)).space) y)))

open P202Specs.RelativeSingularChains
open private rel_supported from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

lemma cone_cycle (m : ℕ) (Q : HObChange.Spec.Orientation (m+2)) :
    (ordinary ℤ ℤ (diskPair (m+3))).d (↑(m+3 : ℕ)) (↑(m+2 : ℕ))
      (rel ℤ (diskPair (m+3)) (act ℤ (ray Q) (m+3) (box (m+3)))) = 0 := by
  rw [rel_boundary ℤ _ (m+2)]
  exact rel_supported ℤ _ ⟨_,(cone_boundary m Q).symm⟩
end Faces
end JointTopology.Bundles.FrameNatural.ConeGeometry
end

noncomputable section
namespace JointTopology.Bundles.FrameNatural.ConeGeometry
open P202.Cellular P202Specs.Topology Loop Loop.Obstruction Loop.Difference
open JointTopology.Homotopy HCellularCover P202.Homology.CellLocalization
open JointTopology.CellQuotients JointTopology.CellChains HCover.Spec
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202Specs.CellularDegrees P202.Homology.CellularDegrees
open P202Specs.SingularChains Top03Specs.LocalSingular
open Top03.UniversalCoverDeckAction HSingLocalCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [CWStructure X]
  {x : X} [CWStructure (Total x)] {L : LocalSystems.integral.{0,u} X}
  (B : Lifted (skeletalSubcomplex X n) x)

abbrev O := ordinaryFunctor.{0,0,u} ℤ ℤ
abbrev Dsk (n : ℕ) := referenceDiskPair.{u} n

/-- On this skeletal pair the entire lower layer is already relative. -/
def includeLayer : layer B.sub n ⟶ total B.sub where
  map := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  mapsTo := by
    rintro a (h|h)
    · exact h
    · change a.val ∈ B.sub.carrier
      rw [B.full,skeletalSubcomplex_carrier,← B.sk]
      exact h

variable {B} (W : C3_7.Model B L)

lemma compareCycle (j : Index B.sub n) (t : (ordinary ℤ ℤ (Dsk.{u} n)).cycles n) :
    ∃ y : CoverChains x (n+1),
    W.p.e.hom.f n ((Incidence.H n).map (CellQuotients.diskMap B.sub n j)
      ((ordinary ℤ ℤ (Dsk n)).homologyπ n t)) =
    (ordinaryDegreeIso ℤ ℤ (total B.sub) n).hom
      ((relativeMap O (CellQuotients.diskMap B.sub n j ≫ includeLayer B)).f n
        ((ordinary ℤ ℤ (Dsk n)).iCycles n t)) +
    C3_7.proj B n (P202Specs.SingularChains.boundary ℤ ℤ (CoverCat x) n y) := by
  obtain ⟨a,ha,z,hz,hs⟩ := W.p.filtered n
  let P := P202Specs.RelativeFundamentalClass.Triple.tripleProjection
    (show (stagePair B.sub (n+1)).subspace ⊆ (layer B.sub n).subspace from
      fun _ hx => Or.inl hx)
  let M := ordinary ℤ ℤ (layer B.sub n)
  let N := ordinary ℤ ℤ (Dsk.{u} n)
  let A := total B.sub
  let k := relativeMap O (includeLayer B)
  let m := relativeMap O (CellQuotients.diskMap B.sub n j)
  let v : M.homology n := (Incidence.H n).map (CellQuotients.diskMap B.sub n j)
    (N.homologyπ n t)
  have zero : M.homologyπ n (z v - cyclesMap m n t) = 0 := by
    rw [map_sub,← ModuleCat.comp_apply z,hs,← ModuleCat.comp_apply,← homologyπ_naturality]
    exact sub_self v
  obtain ⟨b,hb⟩ := DiskGenerator.fill (M := M) (j := ↑(n+1 : ℕ)) (by simp) _ zero
  rw [map_sub,← ModuleCat.comp_apply (cyclesMap m n),cyclesMap_i,ModuleCat.comp_apply] at hb
  have rep : M.iCycles n (z v) = m.f n (N.iCycles n t) + M.d (↑(n+1 : ℕ)) n b := by
    rw [hb]; abel
  let c := k.f (↑(n+1 : ℕ)) b
  obtain ⟨y,hy⟩ := C3_7.proj_surj B (n+1) ((ordinaryDegreeIso ℤ ℤ A (n+1)).hom c)
  refine ⟨y,?_⟩
  have bd : (ordinaryDegreeIso ℤ ℤ A n).hom ((ordinary ℤ ℤ A).d (↑(n+1 : ℕ)) n c) =
      C3_7.proj B n (P202Specs.SingularChains.boundary ℤ ℤ (CoverCat x) n y) := by
    have e := congrArg (fun f => f ((ordinaryDegreeIso ℤ ℤ A (n+1)).hom c))
      (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ A n)
    simp only [ModuleCat.comp_apply,Iso.hom_inv_id_apply] at e
    refine e.trans ?_
    change (nonnegative ℤ ℤ A).d (n+1) n ((ordinaryDegreeIso ℤ ℤ A (n+1)).hom c) = _
    rw [← hy]
    exact congrArg (fun f => f y) ((projection (chainFunctor ℤ ℤ) A).comm (n+1) n)
  have stage : toUnion B.sub (n+1) = P ≫ includeLayer B := rfl
  rw [ha,stage,Functor.map_comp,HomologicalComplex.comp_f,← Category.assoc,← Category.assoc,hz]
  have comp : relativeMap O (CellQuotients.diskMap B.sub n j ≫ includeLayer B) = m ≫ k :=
    (relativeFunctor O).map_comp _ _
  rw [comp,← bd]
  change (ordinaryDegreeIso ℤ ℤ A n).hom (k.f n (M.iCycles n (z v))) = _
  rw [rep,map_add,← ModuleCat.comp_apply (k.f (↑(n+1 : ℕ))),k.comm,ModuleCat.comp_apply,map_add]
  rfl

def upSimplex (a : Sim (Disk n) n) : Simplex (Dsk.{u} n).space n :=
  (simplexEquiv _ _).symm ⟨fun t => ULift.up (simplexEquiv (TopCat.of (Disk n)) n a t),
    continuous_uliftUp.comp (simplexEquiv (TopCat.of (Disk n)) n a).continuous⟩

def diskTerm (a : Sim (Disk n) n) :=
  relativeSimplexChain ℤ ℤ (Dsk.{u} n) n (upSimplex a) 1

def sheetTerm (j : Index B.sub n) (a : Sim (Disk n) n) : CoverChains x n :=
  unitChain (P := total (skeletalSubcomplex X n))
    (image (characteristic (Total x) n j.val) a)

lemma projectTerm (j : Index B.sub n) (a : Sim (Disk n) n) :
    (ordinaryDegreeIso ℤ ℤ (total B.sub) n).hom
      ((relativeMap O (CellQuotients.diskMap B.sub n j ≫ includeLayer B)).f n (diskTerm a)) =
    C3_7.proj B n (sheetTerm (X := X) (x := x) (B := B) j a) := by
  let f := CellQuotients.diskMap B.sub n j ≫ includeLayer B
  have eq : (relativeMap O f).f n (diskTerm a) =
      relativeSimplexChain ℤ ℤ (total B.sub) n (image (characteristic (Total x) n j.val) a) 1 :=
    relativeSimplexChain_map ℤ ℤ f n (upSimplex a) 1
  rw [eq,relativeSimplexChain,← ModuleCat.comp_apply,P202.RelativeSingularChains.ordinary_degree,
    ModuleCat.comp_apply,simplexChainZ]
  erw [Iso.inv_hom_id_apply]
  rfl

variable [ConnectedSpace X]

lemma radialEnd (g : C(Disk n,Total x)) (f : C(Disk n,X))
    (hf : ∀ z, π x (g z) = f z)
    (p : PathClass x (f (center n))) (hp : SubgroupCover.mkClass ⊥ p = g (center n))
    (z : Disk n) :
    SubgroupCover.mkClass ⊥ (p.trans (radial f z)) = g z := by
  have e : (⟨π x, Comparison.continuous_π x⟩ : C(Total x,X)).comp g = f :=
    ContinuousMap.ext hf
  subst f
  exact Comparison.point_end (y := g (center n)) p hp
    ((radius z).map g.continuous) (Comparison.continuous_π x)

lemma evalTerm (i : Index (skeletalSubcomplex X n) n)
    (p : PathClass x (characteristic X n i.val (center n)))
    (hp : SubgroupCover.mkClass ⊥ p = characteristic (Total x) n (B.label n (i,1)).val (center n))
    (v : W.co.X n) (a : Sim (Disk n) n) :
    (W.R.cochains n (W.z n v)).val (sheetTerm (X := X) (x := x) (B := B) (B.label n (i,1)) a) =
      lifted L p (lifted L (radial (characteristic X n i.val) (vertex a 0))
        ((W.z n v).val (image (characteristic X n i.val) a))) := by
  let g := characteristic (Total x) n (B.label n (i,1)).val
  let f := characteristic X n i.val
  let t : Lift (P := total (skeletalSubcomplex X n)) x (image f a) :=
    ⟨image g a,fun z => B.projects n i 1 (simplexEquiv (TopCat.of (Disk n)) n a z)⟩
  exact (W.R.eval n _ t (p.trans (radial f (vertex a 0)))
    (radialEnd g f (B.projects n i 1) p hp _) _).trans (back_trans p _ _)

def coneSimplex {m : ℕ} (Q : HObChange.Spec.Orientation m)
    (a : Simplex (DiskSpec.cube (m+1)).space (m+1)) : Sim (Disk (m+1)) (m+1) :=
  (simplexEquiv _ _).symm ((cone Q.q).comp (simplexEquiv _ _ a))

def coneChain {m : ℕ} (Q : HObChange.Spec.Orientation m) :
    (ordinary ℤ ℤ (Dsk.{u} (m+1))).X (↑(m+1 : ℕ)) :=
  (DiskSpec.boxChain ℤ (m+1)).sum fun a k => k • diskTerm (coneSimplex Q a)

def Fundamental : Prop :=
  ∀ (r : ℕ) (Q : HObChange.Spec.Orientation (r+2)),
    ∃ (e : Orientation.{u} (r+3)) (t : (ordinary ℤ ℤ (Dsk (r+3))).cycles (↑(r+3 : ℕ))),
      (ordinary ℤ ℤ (Dsk (r+3))).iCycles _ t = coneChain Q ∧
      (ordinary ℤ ℤ (Dsk (r+3))).homologyπ _ t = e 1

lemma integral_of_cycle {r : ℕ} (Q : HObChange.Spec.Orientation (r+2))
    (e : Orientation.{u} (r+3)) (t : (ordinary ℤ ℤ (Dsk (r+3))).cycles (↑(r+3 : ℕ)))
    (ht : (ordinary ℤ ℤ (Dsk (r+3))).iCycles _ t = coneChain Q)
    (he : (ordinary ℤ ℤ (Dsk (r+3))).homologyπ _ t = e 1)
    {B : Lifted (skeletalSubcomplex X (r+3)) x} (U : C3_7.Model B L)
    (v : U.co.X (r+3)) (hv : U.co.d (r+3) (r+4) v = 0)
    (i : Index (skeletalSubcomplex X (r+3)) (r+3))
    (p : PathClass x (characteristic X (r+3) i.val (center _)))
    (hp : SubgroupCover.mkClass ⊥ p =
      characteristic (Total x) (r+3) (B.label _ (i,1)).val (center _)) :
    (U.h _ (U.hom.hom.f _ v)).val
      ((Incidence.H (r+3)).map (CellQuotients.diskMap B.sub _ (B.label _ (i,1))) (e 1)) =
    lifted L p (read (U.z _ v).val (characteristic X (r+3) i.val) Q.q) := by
  let j := B.label _ (i,1)
  obtain ⟨y,hy⟩ := compareCycle U j t
  let c : CoverChains x (r+3) :=
    (DiskSpec.boxChain ℤ (r+3)).sum fun a k => k • sheetTerm (X := X) (x := x) (B := B) j (coneSimplex Q a)
  have eq : U.p.e.hom.f (r+3)
      ((Incidence.H (r+3)).map (CellQuotients.diskMap B.sub _ j) (e 1)) =
      C3_7.proj B (r+3) (c + (show CoverChains x (r+3) from
        P202Specs.SingularChains.boundary ℤ ℤ (CoverCat x) (r+3) y)) := by
    rw [← he,hy,ht,map_add]
    simp only [coneChain,c,Finsupp.sum,map_sum,map_zsmul,projectTerm]
  have bd := U.R.codifferential (r+3) (U.z _ v) y
  let := U.M.actions.leftModule (r+4)
  rw [← U.dz,hv,map_zero,(U.R.cochains (r+4)).map_zero] at bd
  let := U.M.actions.leftModule (r+3)
  rw [U.eval _ _ _ _ eq,map_add,← bd]
  have hzero : (0 : ↥(annihilator (P := total (skeletalSubcomplex X (r+3)))
      U.M L (r+4))).val y = 0 := rfl
  rw [hzero,add_zero]
  unfold c read lifted
  simp only [Finsupp.sum,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun w : Coeff L x => (DiskSpec.boxChain ℤ (r+3)) a • w)
    (evalTerm U i p hp v (coneSimplex Q a))

theorem comparison_of_fundamental (h : Fundamental.{u}) : comparisonType.{u} := by
  intro r Q
  obtain ⟨e,t,ht,he⟩ := h r Q
  refine ⟨e,?_⟩
  intro X _ _ _ x _ B
  refine ⟨fun L U => integral_of_cycle Q e t ht he U,?_⟩
  intro U v hv i
  obtain ⟨p,hp⟩ := (pathClassBijective x (characteristic X (r+3) i.val (center _))).surjective
    ⟨_,B.projects _ i 1 (center _)⟩
  exact integral_of_cycle Q e t ht he U v hv i p (congrArg Subtype.val hp)

end JointTopology.Bundles.FrameNatural.ConeGeometry
end
noncomputable section
namespace JointTopology.Bundles.FrameNatural.ConeGeometry
open P202.Cellular CategoryTheory P202Specs.RelativeSingularChains
open P202Specs.SpheresDisks (diskPair)
open JointTopology.Homotopy DiskSpec Topology
open P202.Homology.CellLocalization P202.Homology.CellSums P202.Homology.DiskSumBridge
open P202.Topology.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace Collapse
variable {m : ℕ}

def pole (Q : HObChange.Spec.Orientation m) : (diskPair (m+1)).sub :=
  ⟨boundaryInclusion _ Q.pole,mem_sphere_zero_iff_norm.mp Q.pole.property⟩

def target (Q : HObChange.Spec.Orientation m) : Pair :=
  ⟨(diskPair (m+1)).sub,{pole Q}⟩

def quotient (Q : HObChange.Spec.Orientation m) : cube m ⟶ target Q where
  map := TopCat.ofHom ⟨fun t => ⟨boundaryInclusion _ (Q.q t), mem_sphere_zero_iff_norm.mp
    (Q.q t).property⟩, (continuous_subtype_val.comp Q.q.continuous).subtype_mk _ |>.subtype_mk _⟩
  mapsTo := by
    intro t ht
    exact congrArg (fun a : Sphere (m+1) => (⟨boundaryInclusion _ a,
      mem_sphere_zero_iff_norm.mp a.property⟩ : (diskPair (m+1)).sub)) ((Q.boundary t).mpr ht)

lemma gluing (Q : HObChange.Spec.Orientation m) (g : diskPair m ⟶ cube m) [IsIso g] :
    Nonempty (CellQuotients.Gluing (g ≫ quotient Q) Empty) := by
  have left (x) : (inv g).map (g.map x) = x :=
    congrArg (fun f : diskPair m ⟶ diskPair m => f.map x) (IsIso.hom_inv_id g)
  have right (x) : g.map ((inv g).map x) = x :=
    congrArg (fun f : cube m ⟶ cube m => f.map x) (IsIso.inv_hom_id g)
  have eq {x y} (h : (quotient Q).map x = (quotient Q).map y) : Q.q x = Q.q y :=
    Subtype.ext (congrArg (fun z : (diskPair (m+1)).sub => z.val.val) h)
  have outside {x} (h : Q.q (g.map x) = Q.pole) : x ∈ (diskPair m).subspace :=
    left x ▸ (inv g).mapsTo ((Q.boundary _).mp h)
  refine ⟨⟨Empty.elim,fun x => x.elim,?_,?_,?_⟩⟩
  · let j : Cube m → Empty ⊕ (diskPair m).space := fun a => .inr ((inv g).map a)
    let e : Sphere (m+1) ≃ₜ (diskPair (m+1)).sub :=
      { toFun := fun a => ⟨boundaryInclusion _ a,mem_sphere_zero_iff_norm.mp a.property⟩
        invFun := fun a => ⟨a.val.val,mem_sphere_zero_iff_norm.mpr a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    refine IsQuotientMap.of_comp (show Continuous j from continuous_inr.comp (inv g).map.hom.continuous)
      ?_ ?_
    · exact continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,(g ≫ quotient Q).map.hom.continuous⟩
    have h : Sum.elim (Empty.elim : Empty → (target Q).space) (g ≫ quotient Q).map ∘ j =
        e ∘ Q.q := by
      funext a
      exact congrArg (quotient Q).map (right a)
    rw [h]
    exact e.isQuotientMap.comp Q.quotient
  · intro x
    exact ⟨fun h => outside (Subtype.ext
      (congrArg (fun z : (diskPair (m+1)).sub => z.val.val)
        (show (quotient Q).map (g.map x) = pole Q from h))), fun h => (g ≫ quotient Q).mapsTo h⟩
  · intro x hx y _ h
    rcases Q.injective _ _ (eq (x := g.map x) (y := g.map y) h) with a|a
    · exact (left x).symm.trans ((congrArg (inv g).map a).trans (left y))
    exact (hx (outside a)).elim

theorem iso (Q : HObChange.Spec.Orientation m) :
    IsIso ((Incidence.H m).map (quotient Q)) := by
  obtain ⟨f,hf,_⟩ := DiskProduct.radial m
  let hom := Incidence.H m
  obtain ⟨G⟩ := gluing Q (inv f)
  have h : IsIso (hom.map (inv f ≫ quotient Q)) := by
    apply G.excision ℤ ℤ (isClosed_eq continuous_subtype_val.norm continuous_const)
      {a : Disk m | 1/2 < ‖a.val‖} (isOpen_lt continuous_const continuous_subtype_val.norm)
    refine ⟨?_,outerDiskDeformation m,outerDiskDeformation_zero m,outerDiskDeformation_one m,
      fun x t h => outerDiskDeformation_fixed m x t h⟩
    intro x hx
    change ‖x.val‖ = 1 at hx
    change 1/2 < ‖x.val‖
    rw [hx]
    norm_num
  rw [Functor.map_comp] at h
  exact IsIso.of_isIso_comp_left (hom.map (inv f)) _
end Collapse
end JointTopology.Bundles.FrameNatural.ConeGeometry
end
noncomputable section
namespace JointTopology.Bundles.FrameNatural.ConeGeometry
open CategoryTheory HomologicalComplex JointTopology.Homotopy
open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.SpheresDisks
open P202Specs.LocalOrientation P202.Homology.CellularDegrees.ConnectingBridge
open DiskSpec DiskProduct Faces Collapse
open private act absChain abs_boundary abs_inclusion delta_class represents_unique from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000

def raw (m : ℕ) (Q : HObChange.Spec.Orientation (m+2)) :=
  act ℤ (ray Q) (m+3) (box (m+3))

theorem small (m : ℕ) (Q : HObChange.Spec.Orientation (m+2)) :
    DiskSpec.Fundamental ℤ (diskPair (m+3)) (raw m Q) := by
  let n := m+2
  let P := diskPair (n+1)
  let T := target Q
  let S := sequence (ordinaryFunctor ℤ ℤ) P
  let b := act ℤ (rimMap Q) n (box n)
  let a := raw m Q
  have hs := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P
  have he : S.f.f n (absChain ℤ b) = S.X₂.d (n+1 : ℕ) n (absChain ℤ a) :=
    (abs_inclusion ℤ P b).trans ((congrArg (absChain ℤ (X := P.space) (m := n))
      (cone_boundary m Q).symm).trans (abs_boundary ℤ n a).symm)
  have hc : S.X₁.d n ((n : ℤ)-1) (absChain ℤ b) = 0 :=
    (shortExact_of_degreewise_shortExact S hs).d_eq_zero_of_f_eq_d_apply
      (n+1 : ℕ) n _ _ he _
  have ha : (ordinary ℤ ℤ P).d (n+1 : ℕ) ((↑(n+1 : ℕ) : ℤ)-1) (rel ℤ P a) = 0 := by
    rw [show (↑(n+1 : ℕ) : ℤ)-1 = n by omega]
    exact cone_cycle m Q
  let z := classOf ℤ (ordinary ℤ ℤ P) _ (rel ℤ P a) ha
  refine ⟨z,⟨ha,rfl⟩,?_⟩
  let F := projection (ordinaryFunctor ℤ ℤ) T
  let d := P202Specs.CellularChains.pairConnecting ℤ ℤ P n
  have hd : d z = classOf ℤ S.X₁ n (absChain ℤ b) hc := by
    unfold d
    rw [P202Specs.CellularChains.pairConnecting_eq ℤ ℤ P n hs]
    exact delta_class ℤ (S := S) hs (n+1 : ℕ) n (by simp) (absChain ℤ a) (absChain ℤ b) he ha hc
  have hc' : (ordinary ℤ ℤ T).d n ((n : ℤ)-1) (F.f n (absChain ℤ b)) = 0 := by
    rw [← ModuleCat.comp_apply,F.comm,ModuleCat.comp_apply]
    change F.f ((n : ℤ)-1) (S.X₁.d n ((n : ℤ)-1) (absChain ℤ b)) = _
    rw [hc,map_zero]
  have hr : Represents ℤ T b (homologyMap F (n : ℤ) (d z)) :=
    ⟨hc',(P202.MayerVietoris.classOf_map.{0,0} F _ _ hc hc').symm.trans
      (congrArg (fun v => homologyMap F (n : ℤ) v) hd.symm)⟩
  have : ContractibleSpace P.space := P202.SpheresDisks.disk_contractible _
  have : Nonempty P.space := ⟨⟨0,by simp⟩⟩
  have : IsIso d := pairConnecting_isIso_of_contractible ℤ ℤ P n (by omega)
  have : ContractibleSpace T.sub := by
    change ContractibleSpace ↥({pole Q} : Set (diskPair (m+3)).sub)
    infer_instance
  have : IsIso (homologyMap F (n : ℤ)) := Incidence.Local.projection_iso T (by omega)
  obtain ⟨x,hx,hg⟩ := (DiskProduct.comparison ℤ n).2.1
  have : IsIso ((Incidence.H n).map (quotient Q)) := Collapse.iso Q
  have eq := represents_unique ℤ hr (represents_push ℤ (quotient Q) hx) rfl
  apply (P202.LocalOrientation.generator_map_iff ℤ (asIso d).toLinearEquiv z).mp
  apply (P202.LocalOrientation.generator_map_iff ℤ (asIso (homologyMap F (n : ℤ))).toLinearEquiv (d z)).mp
  change IsGenerator ℤ (homologyMap F (n : ℤ) (d z))
  rw [eq]
  exact (P202.LocalOrientation.generator_map_iff ℤ
    (asIso ((Incidence.H n).map (quotient Q))).toLinearEquiv x).mpr hg
end JointTopology.Bundles.FrameNatural.ConeGeometry
end
noncomputable section
namespace JointTopology.Bundles.FrameNatural.ConeGeometry
open CategoryTheory HomologicalComplex JointTopology.Homotopy
open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.SpheresDisks
open P202Specs.LocalOrientation JointTopology.Incidence Incidence.Raise
open DiskSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 550000
universe u v

namespace Transfer
variable (P : Pair.{0})
abbrev K (T : Pair.{v}) := ordinary ℤ ℤ T

def term (n : ℕ) : (K P).X n ≃ₗ[ℤ] (K (upPair.{u} P)).X n :=
  (ordinaryDegreeIso ℤ ℤ P n).toLinearEquiv.trans <|
    ULift.moduleEquiv.symm.trans <|
      (HomologicalComplex.Hom.isoApp (relIso.{u} P) n).toLinearEquiv.trans
        (ordinaryDegreeIso ℤ ℤ (upPair P) n).symm.toLinearEquiv

lemma step (n : ℕ) (T : Pair.{v}) (b : (nonnegative ℤ ℤ T).X (n+1)) :
      (ordinaryDegreeIso ℤ ℤ T n).hom
        ((K T).d (↑(n+1 : ℕ)) n ((ordinaryDegreeIso ℤ ℤ T (n+1)).inv b)) =
      (nonnegative ℤ ℤ T).d (n+1) n b :=
    congrArg (fun f => f b) (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ T n)

lemma bd (n : ℕ) (a : (K P).X (↑(n+1 : ℕ))) :
    (K (upPair.{u} P)).d (↑(n+1 : ℕ)) n (term P (n+1) a) =
      term P n ((K P).d (↑(n+1 : ℕ)) n a) := by
  let e := relIso.{u} P
  let x := (ordinaryDegreeIso ℤ ℤ P (n+1)).hom a
  let y := e.hom.f (n+1) (ULift.up x)
  apply (ordinaryDegreeIso ℤ ℤ (upPair P) n).toLinearEquiv.injective
  have hx := step n P x
  unfold x at hx
  rw [Iso.hom_inv_id_apply] at hx
  change (ordinaryDegreeIso ℤ ℤ (upPair P) n).hom
      ((K (upPair P)).d _ _ ((ordinaryDegreeIso ℤ ℤ (upPair P) (n+1)).inv y)) =
    (ordinaryDegreeIso ℤ ℤ (upPair P) n).hom
      ((ordinaryDegreeIso ℤ ℤ (upPair P) n).inv
      (e.hom.f n (ULift.up ((ordinaryDegreeIso ℤ ℤ P n).hom ((K P).d _ _ a)))))
  rw [step, Iso.inv_hom_id_apply,hx]
  exact congrArg (fun f => f (ULift.up x)) (e.hom.comm (n+1) n)

lemma zero_iff {M : ChainComplex (ModuleCat.{v} ℤ) ℤ} (n : ℕ) (a : M.cycles (n : ℤ)) :
    M.homologyπ _ a = 0 ↔ ∃ y, M.d (↑(n+1 : ℕ)) n y = M.iCycles _ a := by
  rw [← show (ComplexShape.down ℤ).prev n = ↑(n+1 : ℕ) from
    (ComplexShape.down ℤ).prev_eq' (by simp)]
  exact P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (M.sc (n : ℤ)) _

lemma classes (n : ℕ) (a b : (K P).cycles n)
    (c d : (K (upPair.{u} P)).cycles n)
    (ha : (K (upPair P)).iCycles n c = term P n ((K P).iCycles n a))
    (hb : (K (upPair P)).iCycles n d = term P n ((K P).iCycles n b)) :
    (K (upPair P)).homologyπ n c = (K (upPair P)).homologyπ n d ↔
      (K P).homologyπ n a = (K P).homologyπ n b := by
  rw [← sub_eq_zero,← sub_eq_zero (a := (K P).homologyπ n a),
    ← map_sub,← map_sub,zero_iff,zero_iff,map_sub,map_sub,ha,hb,← map_sub]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨y,rfl⟩ := (term P (n+1)).surjective w
    rw [bd] at hw
    exact ⟨y,(term.{u} P n).injective hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨term P (n+1) w,by rw [bd,hw]⟩

lemma generate (n : ℕ) (z : (K P).cycles (↑(n+1 : ℕ)))
    (h : IsGenerator ℤ ((K P).homologyπ _ z)) :
    ∃ t : (K (upPair.{u} P)).cycles (↑(n+1 : ℕ)),
      (K (upPair P)).iCycles _ t = term P (n+1) ((K P).iCycles _ z) ∧
      IsGenerator ℤ ((K (upPair P)).homologyπ _ t) := by
  let N := K (upPair.{u} P)
  let M := K P
  let i : ℤ := ↑(n+1 : ℕ)
  have next : (ComplexShape.down ℤ).next i = (n : ℤ) :=
    (ComplexShape.down ℤ).next_eq' (by simp [i])
  let a := term.{u} P (n+1) (M.iCycles i z)
  have da : N.d i n a = 0 := by
    unfold N i a
    rw [bd,← ModuleCat.comp_apply,M.iCycles_d]
    exact map_zero _
  let t := N.cyclesMk a n next da
  have ht : N.iCycles i t = a := N.i_cyclesMk _ _ _ _
  refine ⟨t,ht,?_⟩
  apply (Function.bijective_iff_existsUnique _).mpr
  intro y
  obtain ⟨c,rfl⟩ := (ModuleCat.epi_iff_surjective (N.homologyπ i)).mp inferInstance y
  obtain ⟨w,hw⟩ := (term P (n+1)).surjective (N.iCycles i c)
  have dw : M.d i n w = 0 := by
    apply (term.{u} P n).injective
    rw [map_zero,← bd,hw,← ModuleCat.comp_apply,N.iCycles_d]
    rfl
  let b := M.cyclesMk w n next dw
  have hb : N.iCycles i c = term P (n+1) (M.iCycles i b) := by
    rw [show M.iCycles i b = w from M.i_cyclesMk _ _ _ _,hw]
  have iff (k : ℤ) : k • N.homologyπ i t = N.homologyπ i c ↔
      k • M.homologyπ i z = M.homologyπ i b := by
    rw [← map_zsmul,← map_zsmul]
    exact classes P (n+1) _ _ _ _ (by rw [map_zsmul,map_zsmul,map_zsmul,ht]) hb
  simp only [← Int.cast_smul_eq_zsmul ℤ,Int.cast_id] at iff
  obtain ⟨k,hk,hu⟩ := (Function.bijective_iff_existsUnique _).mp h (M.homologyπ i b)
  exact ⟨k,(iff k).mpr hk,fun l hl => hu l ((iff l).mp hl)⟩

lemma degree (T : Pair.{v}) (n : ℕ) (b : Chains ℤ T.space n) :
    (ordinaryDegreeIso ℤ ℤ T n).hom
      ((projection (ordinaryFunctor ℤ ℤ) T).f n
        ((ordinaryNonnegativeIso ℤ ℤ T.space n).inv b)) =
    (projection (chainFunctor ℤ ℤ) T).f n b := by
  rw [← ModuleCat.comp_apply,P202.RelativeSingularChains.ordinary_degree,ModuleCat.comp_apply]
  erw [Iso.inv_hom_id_apply]

lemma map_rel {n : ℕ} (a : Chains ℤ P.space n) :
    term.{u} P n (rel ℤ P a) =
    (projection (ordinaryFunctor ℤ ℤ) (upPair.{u} P)).f n
      ((ordinaryNonnegativeIso ℤ ℤ (upPair P).space n).inv
        (chainEquiv P.space n (ULift.up a))) := by
  let T := upPair.{u} P
  have hp := congrArg (fun f => f (ULift.up a))
    (congrArg (fun f => f.f n) (relIso_proj.{u} P))
  apply (ordinaryDegreeIso ℤ ℤ T n).toLinearEquiv.injective
  change (ordinaryDegreeIso ℤ ℤ T n).hom ((ordinaryDegreeIso ℤ ℤ T n).inv
    ((relIso P).hom.f n (ULift.up ((ordinaryDegreeIso ℤ ℤ P n).hom (rel ℤ P a))))) =
    (ordinaryDegreeIso ℤ ℤ T n).hom _
  rw [Iso.inv_hom_id_apply,rel,degree,degree]
  exact hp
end Transfer
open P202.Cellular P202Specs.CellularChains P202Specs.CellularDegrees HCellularCover
open P202.Homology.DiskBridge Faces
open private act from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

lemma transfer_raw (m : ℕ) (Q : HObChange.Spec.Orientation (m+2)) :
    Transfer.term.{u} (diskPair (m+3)) (m+3)
      (rel ℤ (diskPair (m+3)) (raw m Q)) = coneChain Q := by
  rw [Transfer.map_rel]
  let X := (diskPair (m+3)).space
  let f := (ULift.moduleEquiv.symm.trans (chainEquiv.{u} X (m+3)) :
    Chains ℤ X (m+3) ≃ₗ[ℤ] Chains ℤ (space.{u} X) (m+3))
  let A := Dsk.{u} (m+3)
  change (projection (ordinaryFunctor ℤ ℤ) A).f (↑(m+3 : ℕ))
      ((ordinaryNonnegativeIso ℤ ℤ A.space (m+3)).inv
        (f (act ℤ (ray Q) (m+3) (box (m+3))))) = _
  have eq : box (m+3) = (box (m+3)).sum fun s k => k • Finsupp.single s (1 : ℤ) := by
    simpa only [Finsupp.smul_single_one] using (Finsupp.sum_single (box (m+3))).symm
  rw [eq,coneChain]
  simp only [Finsupp.sum,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro s _
  have h : act ℤ (ray Q) (m+3) (Finsupp.single s 1) =
      Finsupp.single (coneSimplex Q s) 1 :=
    P202.SingularChains.chainMap_single ℤ ℤ (ray Q) (m+3) s 1
  have hu : f (Finsupp.single (coneSimplex Q s) 1) =
      Finsupp.single (upSimplex (coneSimplex Q s)) 1 := by
    change Finsupp.mapDomain (simplexTransport (liftSpace.{u} X) (m+3))
      (Finsupp.single (coneSimplex Q s) (1 : ℤ)) = _
    rw [Finsupp.mapDomain_single]
    rfl
  rw [h,hu]
  rfl

lemma orient {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {x : V}
    (hx : IsGenerator R x) : ∃ e : R ≃ₗ[R] V, x = e 1 :=
  ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton R V x) hx,(one_smul R x).symm⟩

theorem fundamental : Fundamental.{u} := by
  intro m Q
  obtain ⟨z,⟨ha,rfl⟩,hg⟩ := small m Q
  let P := diskPair (m+3)
  let M := Transfer.K P
  let i : ℤ := ↑(m+3 : ℕ)
  let a := rel ℤ P (raw m Q)
  let c := M.cyclesMk a (i-1) ((ComplexShape.down ℤ).next_eq' (by simp [i])) ha
  obtain ⟨t,ht,hg'⟩ := Transfer.generate.{u} P (m+2) c hg
  obtain ⟨e,he⟩ := orient hg'
  refine ⟨e,t,ht.trans ?_,he⟩
  have hc : M.iCycles i c = a := M.i_cyclesMk _ _ _ _
  exact (congrArg (Transfer.term P (m+3)) hc).trans (transfer_raw m Q)

theorem comparison : comparisonType.{u} :=
  comparison_of_fundamental fundamental

end JointTopology.Bundles.FrameNatural.ConeGeometry
end
