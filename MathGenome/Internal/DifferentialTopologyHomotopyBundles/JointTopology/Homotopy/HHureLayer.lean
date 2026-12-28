import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHureLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_6
import Batteries.Tactic.OpenPrivate

/-!
## The bottom homotopy group of a relative cell layer

In paper.tex, lines 7571–7575, the degree is r = n + 2. The horizontal
cube dimension is n + 1. We use one fixed disk chart for the entire layer.

* `represents_unique` compares marked disks and transports their classes.
* `coordinates` records degrees after projecting to individual quotient spheres.
  Compactness gives finite support. The characteristic classes give surjectivity.
* `kernel_projects` shows that every map constant on the base kills the kernel.
  On a finite set of cells, the map factors through the axes in a product of
  spheres. The (r+1)-skeleton is still the axes since r+1 < 2r.
* `Cone.detect` constructs one such map detecting triviality. Extend the
  contraction in the reduced cone over the layer. The resulting map agrees
  on relative classes with the inclusion into the excision pair.
-/

noncomputable section
universe u
open P202Specs.Topology Topology
namespace JointTopology.Homotopy.HHureLayer
open Spec HRel.Spec HMarkedDisk.Spec C1_2.Spec C1_3.Spec
variable {X : Type u} [TopologicalSpace X] {A : Set X} {n : ℕ}
  (L : CellAttachment A Set.univ (n+2)) {v : A} {d : Chart (n+1)}

theorem rim_mem (i : L.Index) :
    Set.MapsTo (characteristic L i) (rim (n+1)) A := by
  intro z hz
  let t : P202.Cellular.Sphere (n+2) := ⟨z.val,hz⟩
  have h : characteristic L i z = (L.attach i t).val :=
    congrArg Subtype.val (L.boundary i t)
  rw [h]
  exact (L.attach i t).property

open Path.Homotopic.Quotient in
theorem path_independent (h : HSphereConn.Spec.ConnectedBelow 2 A) {x y : A}
    (p q : Path x y) : p.Homotopic q := by
  have := h.2.2 0 (by decide) x
  have : Subsingleton (Pi1 A x) := (higherPiOneEquiv x).surjective.subsingleton
  have hloop (a b : PathClass x x) : a = b :=
    congrArg pathClass (Subsingleton.elim (ofClass a) (ofClass b))
  apply Path.Homotopic.Quotient.exact
  have he := congrArg (fun a : PathClass x x => trans a (mk q))
    (hloop (trans (mk p) (symm (mk q))) (refl x))
  simpa using he

theorem represents_unique [P202.Cellular.CWStructure A]
    (hv : ∀ k : ℕ, k < 2 → P202.Cellular.skeleton A k = {v})
    (hd : good d) (i : L.Index) : ∃! b, represents L v d i b := by
  have conn := HSphereConn.connectedOfSkeleton v (by decide : 0 < 2) hv
  have := conn.2.1 (by decide)
  let x : A := ⟨characteristic L i (d 0),
    rim_mem L i ((hd 0).mpr (Or.inl (Or.inr rfl)))⟩
  obtain ⟨a,ha⟩ := (HMarkedDisk.comparison _ d hd X A x).2.1
    (characteristic L i) ⟨rfl,rim_mem L i⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined x v
  obtain ⟨E,hE,uniq⟩ := (C1_3.existence.2 X A x v p (n+1)).1
  refine ⟨E (cls a), ⟨x,a,p,E,ha,hE,rfl⟩, ?_⟩
  rintro b ⟨y,c,q,F,⟨H⟩,hF,rfl⟩
  have hy : y = x := Subtype.ext ((H.prop 0).1.symm.trans (H.apply_zero _))
  subst y
  have hq := ((C1_3.action X (n+1)).2 A x v v q (Path.refl v) F
    (Equiv.refl _) hF (by
      intro a b H
      exact Quotient.sound (show ContinuousMap.HomotopicWith a.val b.val _ from
        ⟨⟨H.toHomotopy,H.trace⟩⟩))).2.2 p (path_independent conn q p)
  have hc := (HMarkedDisk.comparison _ d hd X A x).2.2 c a |>.mpr
    ((ContinuousMap.HomotopicWith.symm ⟨H⟩).trans ha)
  rw [uniq F hq, hc]

set_option maxHeartbeats 800000
theorem interior_of_not_rim (z : D (n+1)) (hz : z ∉ rim (n+1)) :
    ∃ t : P202.Cellular.OpenDisk (n+2), P202.Cellular.interiorInclusion _ t = z :=
  by
    have h : dist z.val 0 ≤ 1 := z.property
    have ne : dist z.val 0 ≠ 1 := hz
    exact ⟨⟨z.val,lt_of_le_of_ne h ne⟩,rfl⟩

theorem in_base_iff (i : L.Index) (z : D (n+1)) :
    characteristic L i z ∈ A ↔ z ∈ rim (n+1) := by
  refine ⟨fun h => ?_, fun h => rim_mem L i h⟩
  by_contra hz
  obtain ⟨t,rfl⟩ := interior_of_not_rim z hz
  exact L.interior_new i t h

theorem glueAlong {Y : Type*} [TopologicalSpace Y] (y : C(A,Y))
    (g : L.Index → C(D (n+1),Y)) (hg : ∀ i z, ∀ h : z ∈ rim (n+1), g i z = y ⟨_,rim_mem L i h⟩) :
    ∃ f : C(X,Y), (∀ a : A, f a = y a) ∧ ∀ i z, f (characteristic L i z) = g i z := by
  let U := A ⊕ (Σ _ : L.Index, D (n+1))
  let k : C(U, (Set.univ : Set X)) := ⟨_,L.quotient_map.continuous⟩
  let l : C(U,Y) := ⟨Sum.elim y (fun p => g p.1 p.2),
    continuous_sum_dom.mpr ⟨y.continuous,continuous_sigma fun i => (g i).continuous⟩⟩
  have base (u : U) (hu : (k u).val ∈ A) : l u = y ⟨_,hu⟩ := by
    rcases u with a | ⟨i,z⟩
    · rfl
    · exact hg i z ((in_base_iff L i z).mp hu)
  have outside (u : U) (hu : (k u).val ∉ A) :
      ∃ (i : L.Index) (t : P202.Cellular.OpenDisk (n+2)),
        u = Sum.inr ⟨i,P202.Cellular.interiorInclusion _ t⟩ := by
    rcases u with a | ⟨i,z⟩
    · exact (hu a.property).elim
    obtain ⟨t,rfl⟩ := interior_of_not_rim z (fun hz => hu (rim_mem L i hz))
    exact ⟨i,t,rfl⟩
  have fac : Function.FactorsThrough l k := by
    intro a b hab
    by_cases ha : (k a).val ∈ A
    · exact (base a ha).trans ((congrArg y (Subtype.ext (congrArg (fun x : (Set.univ : Set X) => x.val) hab))).trans (base b (hab ▸ ha)).symm)
    have hb : (k b).val ∉ A := hab ▸ ha
    obtain ⟨i,t,rfl⟩ := outside a ha
    obtain ⟨j,s,rfl⟩ := outside b hb
    have h : (i,t) = (j,s) := L.interior_distinct hab
    cases h
    rfl
  have hk : IsQuotientMap k := L.quotient_map
  let f := hk.lift l fac
  have hf (a : U) : f (k a) = l a := DFunLike.congr_fun (hk.lift_comp l fac) a
  exact ⟨⟨fun x => f ⟨x,Set.mem_univ _⟩,f.continuous.comp (continuous_id.subtype_mk _)⟩,
    fun a => hf (Sum.inl a), fun i z => hf (Sum.inr ⟨i,z⟩)⟩

theorem glue {Y : Type} [TopologicalSpace Y] (y : Y)
    (g : L.Index → C(D (n+1),Y)) (hg : ∀ i z, z ∈ rim (n+1) → g i z = y) :
    ∃ f : C(X,Y), (∀ a : A, f a = y) ∧ ∀ i z, f (characteristic L i z) = g i z := by
  exact glueAlong L (ContinuousMap.const _ y) g hg

open private joinCube joined from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk

section Projection
variable {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X,Y)) (hf : ∀ x : A, f x = y)
include hf in
theorem boundary_value {x : A} {g : C(Box (n+1),X)}
    (hg : admissible (n+1) A x g) (z : UnitCube (n+2)) (hz : z ∈ CubeBoundary (n+2)) :
    f (g ((joinCube (n+1)).symm z)) = y := by
  have hs := (joined ((joinCube (n+1)).symm z)).mp (by simpa using hz)
  rcases hs with h | h
  · rw [hg.1 _ h, hf x]
  · exact hf ⟨_,hg.2 h⟩

def projectCube {x : A} (a : relativeCube (n+1) A x) : CubeMap (n+2) y :=
  ⟨f.comp (a.val.comp ⟨(joinCube (n+1)).symm, (joinCube _).symm.continuous⟩),
    boundary_value f hf a.property⟩

include hf in
theorem moving_eq {x : A} {p : Path x v} {a : relativeCube (n+1) A x}
    {b : relativeCube (n+1) A v} (H : Moving p a b) :
    cubeClass (projectCube f hf a) = cubeClass (projectCube f hf b) := by
  apply (C1_1.representatives.2 (n+2) Y y _ _).mpr
  exact ⟨{
    toFun := fun z => f (H.toHomotopy (z.1,(joinCube (n+1)).symm z.2))
    continuous_toFun := f.continuous.comp (H.toHomotopy.continuous.comp
      (continuous_fst.prodMk ((joinCube _).symm.continuous.comp continuous_snd)))
    map_zero_left := fun z => congrArg f (H.toHomotopy.apply_zero _)
    map_one_left := fun z => congrArg f (H.toHomotopy.apply_one _)
    prop' := fun t z hz => (boundary_value f hf (H.trace t) z hz).trans
      ((projectCube f hf a).property z hz).symm }⟩

def project (n : ℕ) (v : A) : relativePi (n+1) A v → HigherPi (n+2) Y y :=
  Quotient.lift (fun a => cubeClass (projectCube f hf a)) (by
    rintro a b ⟨H⟩
    exact moving_eq f hf (p := Path.refl v) ⟨H.toHomotopy,H.prop⟩)


theorem project_snoc (a : relativeCube (n+1) A v) (t : Box (n+1)) :
    (projectCube f hf a).val (snoc t) = f (a.val t) :=
  congrArg (fun z => f (a.val z)) ((joinCube (n+1)).symm_apply_apply t)

theorem project_mul [G : Group (relativePi (n+1) A v)] (hG : laws G)
    (a b : relativePi (n+1) A v) :
    project f hf n v (a*b) = project f hf n v a * project f hf n v b := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  obtain ⟨c,hc,he⟩ := hG 0 a b
  change project f hf n v (cls a * cls b) = _
  rw [← he]
  change cubeClass (projectCube f hf c) =
    cubeClass (projectCube f hf a) * cubeClass (projectCube f hf b)
  rw [← (C1_1.operations.1 (n+1) Y y).1 (Fin.castSucc (0 : Fin (n+1)))]
  apply congrArg cubeClass
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  obtain ⟨⟨w,t⟩,rfl⟩ := (joinCube (n+1)).surjective z
  let y' : ({y} : Set Y) := ⟨y,rfl⟩
  have h := C1_2.restrictProduct (x := y') 0 (projectCube f hf a) (projectCube f hf b) w t
  refine (project_snoc f hf c (w,t)).trans (Eq.trans ?_ h.symm)
  rw [hc w t]
  split_ifs <;> exact (project_snoc f hf _ _).symm

theorem project_disk (hd : good d) (i : L.Index) {b : relativePi (n+1) A v}
    (hb : represents L v d i b) (q : CubeMap (n+2) y)
    (hq : ∀ z, f (characteristic L i (d ((joinCube (n+1)).symm z))) = q.val z) :
    project f hf n v b = cubeClass q := by
  obtain ⟨x,a,p,E,⟨H⟩,hE,rfl⟩ := hb
  obtain ⟨c,⟨M⟩⟩ := (C1_3.existence.2 X A x v p (n+1)).2 a
  rw [hE _ _ M]
  change cubeClass (projectCube f hf c) = _
  rw [← moving_eq f hf M]
  symm
  apply (C1_1.representatives.2 (n+2) Y y _ _).mpr
  refine ⟨{
    toFun := fun z => f (H (z.1,d ((joinCube (n+1)).symm z.2)))
    continuous_toFun := f.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (d.continuous.comp ((joinCube _).symm.continuous.comp continuous_snd))))
    map_zero_left := fun z => (congrArg f (H.apply_zero _)).trans (hq z)
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    refine (congrArg f (H.apply_one _)).trans ?_
    exact congrArg (fun t => f (a.val t)) (d.symm_apply_apply _)
  · intro t z hz
    have hm := (hd ((joinCube (n+1)).symm z)).mpr
      ((joined _).mp (by simpa using hz))
    exact (hf ⟨_,(H.prop t).2 hm⟩).trans (q.property z hz).symm

end Projection

def diskQuotient (d : Chart (n+1)) {p : C1_1.Spec.Sphere (n+2)}
    (Q : CubeMap (n+2) p) : C(D (n+1),C1_1.Spec.Sphere (n+2)) :=
  let e := d.symm.trans (joinCube (n+1))
  Q.val.comp ⟨e,e.continuous⟩

def detects (d : Chart (n+1)) {p : C1_1.Spec.Sphere (n+2)}
    (Q : CubeMap (n+2) p) (v : A) (i : L.Index)
    (Dg : relativePi (n+1) A v → ℤ) : Prop :=
  ∃ (f : C(X,C1_1.Spec.Sphere (n+2))) (hf : ∀ x : A, f x = p),
    (∀ z, f (characteristic L i z) = diskQuotient d Q z) ∧
    (∀ j, j ≠ i → ∀ z, f (characteristic L j z) = p) ∧
    ∀ a, Dg a = 0 → project f hf n v a = 1

theorem detector {p : C1_1.Spec.Sphere (n+2)} (Q : CubeMap (n+2) p)
    (hQ : C2_6.Spec.presentation Q) (hd : good d) (v : A)
    [G : Group (relativePi (n+1) A v)] (hG : laws G) (i : L.Index) :
    ∃ D : relativePi (n+1) A v → ℤ, (∀ a b, D (a*b) = D a + D b) ∧
      (∀ j b, represents L v d j b → D b = Finsupp.single j (1 : ℤ) i) ∧
      detects L d Q v i D ∧
      ∀ a : relativeCube (n+1) A v, (∀ t z, z ∉ rim (n+1) →
        a.val t ≠ characteristic L i z) → D (cls a) = 0 := by
  classical
  obtain ⟨hq,hb,hi⟩ := hQ
  let q := Q.val
  obtain ⟨_,deg,hdeg,_⟩ := (C2_6.degree n p).2 Q ⟨hq,hb,hi⟩
  let e := d.symm.trans (joinCube (n+1))
  let g : C(HMarkedDisk.Spec.D (n+1), C1_1.Spec.Sphere (n+2)) :=
    q.comp ⟨e,e.continuous⟩
  let w (j : L.Index) := if j = i then g else ContinuousMap.const _ p
  have hw (j : L.Index) (z) (hz : z ∈ rim (n+1)) : w j z = p := by
    unfold w
    split
    · exact (hb _).mpr ((joined _).mpr ((hd _).mp (by simpa using hz)))
    · rfl
  obtain ⟨f,hf,he⟩ := glue L p w hw
  refine ⟨fun a => deg (Additive.ofMul (project f hf n v a)), ?_, ?_, ?_, ?_⟩
  · intro a b
    dsimp only
    rw [project_mul f hf hG, ofMul_mul, map_add]
  · intro j b h
    dsimp only
    by_cases hji : j = i
    · subst j
      rw [project_disk L f hf hd i h Q, hdeg,Finsupp.single_eq_same]
      intro z
      rw [he]
      simp only [w, ite_true, g, ContinuousMap.comp_apply]
      change q (joinCube _ (d.symm (d ((joinCube _).symm z)))) = q z
      rw [d.symm_apply_apply,Homeomorph.apply_symm_apply]
    · rw [project_disk L f hf hd j h GenLoop.const, (C1_1.operations.1 (n+1) _ p).2.1,
        ofMul_one, map_zero,Finsupp.single_eq_of_ne (Ne.symm hji)]
      intro z
      rw [he]
      simp only [w,ite_eq_right hji]
      rfl
  · refine ⟨f,hf,fun z => ?_,fun j hj z => ?_,?_⟩
    · rw [he]
      simp only [w,ite_true]
      rfl
    · rw [he]
      simp [w,hj]
    · intro a ha
      apply Additive.ofMul.injective
      apply deg.injective
      rw [ofMul_one,map_zero]
      exact ha
  · intro a ha
    have hc : projectCube f hf a = GenLoop.const := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro z
      let t := (joinCube (n+1)).symm z
      change f (a.val t) = p
      obtain ⟨u,hu⟩ := L.quotient_map.surjective ⟨a.val t,Set.mem_univ _⟩
      rcases u with x | ⟨j,s⟩
      · have hx : x.val = a.val t := congrArg Subtype.val hu
        rw [← hx,hf]
      · have hx : characteristic L j s = a.val t := congrArg Subtype.val hu
        rw [← hx,he]
        by_cases h : j = i
        · subst j
          exact hw _ _ (Classical.byContradiction fun h => ha _ _ h hx.symm)
        · simp [w,h]
    change deg (Additive.ofMul (cubeClass (projectCube f hf a))) = _
    rw [hc,(C1_1.operations.1 (n+1) _ p).2.1,ofMul_one,map_zero]

open Set P202.Cellular in
theorem finite_indices {K : Set X} (hK : IsCompact K) (S : Set L.Index)
    (hits : ∀ i ∈ S, ∃ t : OpenDisk (n+2),
      Spec.characteristic L i (interiorInclusion _ t) ∈ K) : S.Finite := by
  classical
  choose t ht using fun i : S => hits i.val i.property
  let f (i : S) := Spec.characteristic L i.val (interiorInclusion _ (t i))
  have out (i : S) : f i ∉ A := L.interior_new _ _
  have unique (i : S) (j : L.Index) (z : D (n+1))
      (e : f i = Spec.characteristic L j z) :
      i.val = j ∧ interiorInclusion _ (t i) = z := by
    obtain ⟨w,rfl⟩ := interior_of_not_rim z
      (fun h => out i (e.symm ▸ rim_mem L j h))
    have h : (i.val,t i) = (j,w) := L.interior_distinct (Subtype.ext e)
    exact ⟨congrArg Prod.fst h,congrArg (interiorInclusion _) (congrArg Prod.snd h)⟩
  have inj : Function.Injective f := fun i j h => Subtype.ext (unique i j.val _ h).1
  have closed (B : Set X) (hB : B ⊆ range f) : IsClosed B := by
    let u : X → (univ : Set X) := fun x => ⟨x,mem_univ _⟩
    have hu : Continuous u := continuous_id.subtype_mk _
    suffices h : IsClosed ((Subtype.val : ↥(univ : Set X) → X) ⁻¹' B) from h.preimage hu
    apply L.quotient_map.isClosed_preimage.mp
    apply isClosed_sum_iff.mpr
    constructor
    · suffices h : (Set.inclusion L.le) ⁻¹' ((Subtype.val : ↥(univ : Set X) → X) ⁻¹' B) = ∅ from h.symm ▸ isClosed_empty
      apply Set.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨i,hi⟩ := hB (show a.val ∈ B from ha)
      exact (out i (hi.symm ▸ a.property)).elim
    · apply isClosed_sigma_iff.mpr
      intro j
      apply Set.Subsingleton.isClosed
      intro a ha b hb
      obtain ⟨i,hi⟩ := hB (show Spec.characteristic L j a ∈ B from ha)
      obtain ⟨k,hk⟩ := hB (show Spec.characteristic L j b ∈ B from hb)
      obtain ⟨h₁,h₂⟩ := unique i j a hi
      obtain ⟨h₃,h₄⟩ := unique k j b hk
      have e : i = k := Subtype.ext (h₁.trans h₃.symm)
      subst k
      exact h₂.symm.trans h₄
  have hc := hK.of_isClosed_subset (closed _ Subset.rfl) (range_subset_iff.mpr ht)
  apply finite_coe_iff.mp
  apply (finite_range_iff inj).mp
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  refine ⟨(range f \ {x})ᶜ, (closed _ sdiff_subset).isOpen_compl, ?_⟩
  ext y
  by_cases e : y = x
  · subst y
    simp [hx]
  · simp [e]

theorem coordinates {p : C1_1.Spec.Sphere (n+2)} (Q : CubeMap (n+2) p)
    (hQ : C2_6.Spec.presentation Q) (hd : good d) (v : A)
    [G : Group (relativePi (n+1) A v)] (hG : laws G) :
    ∃ e : Additive (relativePi (n+1) A v) →+ (L.Index →₀ ℤ),
      (∀ i b, represents L v d i b → e (Additive.ofMul b) = Finsupp.single i 1) ∧
      ∀ i, detects L d Q v i (fun a => e (Additive.ofMul a) i) := by
  classical
  choose D hm he hdet hz using detector L Q hQ hd v hG
  have fin (b : relativePi (n+1) A v) : {i | D i b ≠ 0}.Finite := by
    induction b using Quotient.inductionOn with | _ a =>
    apply finite_indices L (isCompact_range a.val.continuous)
    intro i hi
    by_contra h
    apply hi
    apply hz i a
    intro t z hne e
    obtain ⟨s,rfl⟩ := interior_of_not_rim z hne
    exact h ⟨s,t,e⟩
  let e (b : relativePi (n+1) A v) : L.Index →₀ ℤ :=
    ⟨(fin b).toFinset, fun i => D i b, fun i => Set.Finite.mem_toFinset _⟩
  refine ⟨AddMonoidHom.mk' (fun a => e a.toMul) ?_, ?_, hdet⟩
  · intro a b
    exact Finsupp.ext fun i => hm i a.toMul b.toMul
  · intro i b hb
    exact Finsupp.ext fun j => he j i b hb

theorem coordinates_surjective [P202.Cellular.CWStructure A]
    (hv : ∀ k : ℕ, k < 2 → P202.Cellular.skeleton A k = {v})
    (hd : good d) [G : Group (relativePi (n+1) A v)]
    (e : Additive (relativePi (n+1) A v) →+ (L.Index →₀ ℤ))
    (he : ∀ i b, represents L v d i b → e (Additive.ofMul b) = Finsupp.single i 1) :
    Function.Surjective e := by
  intro a
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨0,map_zero e⟩
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y,map_add e x y⟩
  | single i k =>
    obtain ⟨b,hb,_⟩ := represents_unique L hv hd i
    refine ⟨k • Additive.ofMul b, ?_⟩
    rw [map_zsmul,he i b hb]
    change k • (Finsupp.singleAddHom i : ℤ →+ _) 1 = _
    rw [← map_zsmul,smul_eq_mul,mul_one]
    rfl

section Wedge
open Set P202.Cellular HCG HCGMaps
variable {ι Y : Type} [Fintype ι] [TopologicalSpace Y] {y : Y}

def axes (y : Y) (x : ι → Y) : Prop := ∀ i j, x i ≠ y → x j ≠ y → i = j

theorem product_skeleton (hm : HSphereConn.Spec.Model (n+2) Unit Y y (fun _ => {y}ᶜ)) :
    ∃ _ : CWStructure (K (ι → Y)), ∀ x : K (ι → Y),
      x ∈ skeleton (K (ι → Y)) ((n+3 : ℕ) : ℤ) ↔ axes y (forgetK x) := by
  classical
  obtain ⟨cw,v,_,hv,ho,hempty,_,_,_⟩ := hm
  let := cw
  let X : ι → Type := fun _ => Y
  let order := fun m (c : HCells.Layer X m) =>
    (HCells.ordering (HCells.dim X c.val) m c.property).some
  obtain ⟨q,hq,_⟩ := HCells.disks
  obtain ⟨P,e,_,ho',_⟩ := HCells.product X q hq order
  let := P
  have dimTest (x : HCells.Box X) (m : ℕ) (c : HCells.Layer X m)
      (h : x ∈ openCell (HCells.Box X) m (e m c)) :
      m ≤ n+3 ↔ axes y (forgetK x) := by
    let d := HCells.dim X c.val
    have hs : ∑ i, d i = m := c.property
    have atCell := (ho' m c x).mp h
    have zero (i : ι) : d i = 0 ↔ forgetK x i = y := by
      suffices hh : ∀ (k : ℕ) (a : Cell Y k), forgetK x i ∈ openCell Y k a →
          (k = 0 ↔ forgetK x i = y) from hh _ (c.val i).2 (atCell i)
      intro k a hi
      constructor
      · rintro rfl
        rw [hv a,ho] at hi
        exact hi
      · intro hy
        have h0 : forgetK x i ∈ openCell Y 0 v := by rw [ho]; exact hy
        have he : (⟨k,a⟩ : Σ k, Cell Y k) = ⟨0,v⟩ :=
          CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ hi h0
        exact congrArg Sigma.fst he
    have large (i : ι) (hi : forgetK x i ≠ y) : d i = n+2 := by
      by_contra hn
      exact (hempty (d i) (mt (zero i).mp hi) hn).false (c.val i).2
    constructor
    · intro hle i j hi hj
      by_contra hij
      have hsum : ∑ k ∈ ({i,j} : Finset ι), d k ≤ m := by
        rw [← hs]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair hij,large i hi,large j hj] at hsum
      omega
    · intro ha
      rw [← hs]
      by_cases h : ∀ i, forgetK x i = y
      · rw [Finset.sum_eq_zero (fun i _ => (zero i).mpr (h i))]
        omega
      push Not at h
      obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hji =>
        (zero j).mpr (Classical.byContradiction fun hj => hji (ha j i hj hi))),large i hi]
      omega
  refine ⟨P,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp hx
    obtain ⟨c,hc⟩ := mem_iUnion.mp h
    obtain ⟨b,rfl⟩ := (e m).surjective c
    exact (dimTest x m b hc).mp (by omega)
  · intro ha
    obtain ⟨⟨m,c⟩,hc⟩ := HCells.selectCell x
    obtain ⟨b,rfl⟩ := (e m).surjective c
    have h := (dimTest x m b hc).mpr ha
    exact mem_iUnion₂.mpr ⟨m,by omega,mem_iUnion.mpr ⟨_,hc⟩⟩

open scoped unitInterval in
theorem compress_axes (hm : HSphereConn.Spec.Model (n+2) Unit Y y (fun _ => {y}ᶜ))
    (F : C(Box (n+2), ι → Y))
    (hb : ∀ z, z ∈ J (n+2) ∨ z ∈ T (n+2) → axes y (F z)) :
    ∃ G : C(Box (n+2), ι → Y), (∀ z, axes y (G z)) ∧
      ∀ z, z ∈ J (n+2) ∨ z ∈ T (n+2) → G z = F z := by
  obtain ⟨cw,hs⟩ := product_skeleton (ι := ι) hm
  let := cw
  obtain ⟨e,he⟩ := HMarkedDisk.charts (n+2)
  let f : C(D (n+2), K (ι → Y)) :=
    ⟨forgetK.symm ∘ (F ∘ e.symm), liftContinuous (F.continuous.comp e.symm.continuous)⟩
  have hf (z : Sphere (n+3)) : f (boundaryInclusion _ z) ∈
      skeleton (K (ι → Y)) ((n+3 : ℕ) : ℤ) := by
    apply (hs _).mpr
    apply hb
    apply (he _).mp
    rw [e.apply_symm_apply]
    exact z.property
  obtain ⟨g,hg,⟨H⟩⟩ := diskIntoSkeleton (n+3) (n+3) le_rfl f hf
  refine ⟨⟨forgetK ∘ g ∘ e,forgetContinuous.comp (g.continuous.comp e.continuous)⟩,
    fun z => (hs _).mp (hg (mem_range_self _)),?_⟩
  intro z hz
  have hz' : e z ∈ range (boundaryInclusion _) := ⟨⟨_,(he z).mpr hz⟩,rfl⟩
  have h := (H.apply_one _).symm.trans (H.eq_fst 1 hz')
  change forgetK (g (e z)) = F z
  rw [h]
  exact congrArg F (e.symm_apply_apply z)


variable {Z : Type u} [TopologicalSpace Z] {p : Z}

theorem axes_glue [T2Space Y] {B : Type} [TopologicalSpace B]
    (F : C(B, ι → Y)) (ha : ∀ b, axes y (F b))
    (g : ι → C(Y,Z)) (hg : ∀ i, g i y = p) :
    ∃ G : C(B,Z), (∀ b, (∀ i, F b i = y) → G b = p) ∧
      ∀ b i, F b i ≠ y → G b = g i (F b i) := by
  classical
  let G (b : B) := if h : ∃ i, F b i ≠ y then g h.choose (F b h.choose) else p
  have off (b) (h : ∀ i, F b i = y) : G b = p := by simp [G,h]
  have onAxis (b i) (h : F b i ≠ y) : G b = g i (F b i) := by
    have ex : ∃ i, F b i ≠ y := ⟨i,h⟩
    unfold G
    rw [dite_eq_left ex,ha b ex.choose i ex.choose_spec h]
  refine ⟨⟨G,continuous_iff_isClosed.mpr ?_⟩,off,onAxis⟩
  intro S hS
  let A₀ : Set B := {b | ∀ i, F b i = y}
  let A₁ (i : ι) : Set B := {b | ∀ j, j ≠ i → F b j = y}
  have e : G ⁻¹' S = (A₀ ∩ (fun _ : B => p) ⁻¹' S) ∪
      ⋃ i, A₁ i ∩ (fun b => g i (F b i)) ⁻¹' S := by
    ext b
    constructor
    · intro h
      by_cases hb : ∀ i, F b i = y
      · exact Or.inl ⟨hb,(off b hb) ▸ (show G b ∈ S from h)⟩
      push Not at hb
      obtain ⟨i,hi⟩ := hb
      exact Or.inr (mem_iUnion.mpr ⟨i,fun j hj =>
        Classical.byContradiction fun h => hj (ha b j i h hi),
        by change g i (F b i) ∈ S; rw [← onAxis b i hi]; exact h⟩)
    · rintro (⟨h,hp⟩|h)
      · change G b ∈ S
        rw [off b h]
        exact hp
      obtain ⟨i,hi,hg'⟩ := mem_iUnion.mp h
      change G b ∈ S
      change g i (F b i) ∈ S at hg'
      by_cases hb : F b i = y
      · rw [hb,hg] at hg'
        rw [off b (fun j => if e : j = i then e.symm ▸ hb else hi j e)]
        exact hg'
      rw [onAxis b i hb]
      exact hg'
  rw [e]
  have hc (i : ι) : Continuous (fun b => F b i) := (continuous_apply i).comp F.continuous
  have h0 : IsClosed A₀ := by
    simp only [A₀,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (hc i) continuous_const
  apply IsClosed.union (h0.inter (hS.preimage continuous_const))
  apply isClosed_iUnion_of_finite
  intro i
  refine IsClosed.inter ?_ (hS.preimage ((g i).continuous.comp (hc i)))
  simp only [A₁,ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (hc j) continuous_const

theorem axes_null [T2Space Y]
    (hm : HSphereConn.Spec.Model (n+2) Unit Y y (fun _ => {y}ᶜ))
    (a : ι → CubeMap (n+2) y) (ha : ∀ i, cubeClass (a i) = 1)
    (haxes : ∀ z, axes y (fun i => (a i).val z))
    (g : ι → C(Y,Z)) (hg : ∀ i, g i y = p) (b : CubeMap (n+2) p)
    (h0 : ∀ z, (∀ i, (a i).val z = y) → b.val z = p)
    (h1 : ∀ z i, (a i).val z ≠ y → b.val z = g i ((a i).val z)) :
    cubeClass b = 1 := by
  have hs (i) := (C1_1.representatives.2 _ Y y (a i) GenLoop.const).mp
    ((ha i).trans (C1_1.operations.1 (n+1) Y y).2.1.symm)
  let H (i) := (hs i).some
  let F : C(Box (n+2),ι → Y) :=
    ⟨fun z i => H i (z.2,z.1),continuous_pi fun i => (H i).continuous.comp continuous_swap⟩
  have e0 (z i) : F (z,0) i = (a i).val z := (H i).apply_zero _
  have e1 (z i) : F (z,1) i = y := (H i).apply_one _
  have eb (z) (hz : z ∈ CubeBoundary (n+2)) (t i) : F (z,t) i = y :=
    ((H i).eq_fst t hz).trans ((a i).property z hz)
  have hf (z) (hz : z ∈ J (n+2) ∨ z ∈ T (n+2)) : axes y (F z) := by
    rcases z with ⟨z,t⟩
    rcases hz with (h|h)|h
    · exact fun i _ hi _ => (hi (eb z h t i)).elim
    · change t = 0 at h
      subst t
      rw [funext (e0 z)]
      exact haxes z
    · change t = 1 at h
      subst t
      exact fun i _ hi _ => (hi (e1 z i)).elim
  obtain ⟨G,haG,hG⟩ := compress_axes hm F hf
  obtain ⟨l,hl,hl'⟩ := axes_glue G haG g hg
  rw [← (C1_1.operations.1 (n+1) Z p).2.1]
  apply (C1_1.representatives.2 _ Z p _ _).mpr
  refine ⟨{
    toFun := fun z => l (z.2,z.1)
    continuous_toFun := l.continuous.comp continuous_swap
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    have h := (hG (z,0) (Or.inl (Or.inr rfl))).trans (funext (e0 z))
    by_cases h' : ∀ i, (a i).val z = y
    · exact (hl _ (by rw [h]; exact h')).trans (h0 z h').symm
    push Not at h'
    obtain ⟨i,hi⟩ := h'
    exact (hl' _ i (by rw [h]; exact hi)).trans
      ((congrArg (g i) (congrFun h i)).trans (h1 z i hi).symm)
  · exact fun z => hl (z,1) (by rw [hG _ (Or.inr rfl)]; exact e1 z)
  · intro t z hz
    exact (hl (z,t) (by rw [hG _ (Or.inl (Or.inl hz))]; exact eb z hz t)).trans
      (b.property z hz).symm

end Wedge

variable {p : C1_1.Spec.Sphere (n+2)} {Q : CubeMap (n+2) p}
  {Z : Type u} [TopologicalSpace Z] {o : Z}

theorem descend_disk (hd : good d) (hQ : C2_6.Spec.presentation Q)
    (q : C(X,Z)) (hq : ∀ x : A, q x = o) (i : L.Index) :
    ∃ g : C(C1_1.Spec.Sphere (n+2),Z), g p = o ∧
      ∀ z, g (diskQuotient d Q z) = q (characteristic L i z) := by
  let e := d.symm.trans (joinCube (n+1))
  have hk : IsQuotientMap (diskQuotient d Q) := hQ.1.comp e.isQuotientMap
  have rim' (z) : diskQuotient d Q z = p ↔ z ∈ rim (n+1) := by
    change Q.val (joinCube _ (d.symm z)) = p ↔ _
    rw [hQ.2.1,joined,← hd,d.apply_symm_apply]
  let l := q.comp (characteristic L i)
  have base (z) (hz : diskQuotient d Q z = p) : l z = o :=
    hq ⟨_,rim_mem L i ((rim' z).mp hz)⟩
  have fac : Function.FactorsThrough l (diskQuotient d Q) := by
    intro a b h
    rcases hQ.2.2 (e a) (e b) h with he | he
    · exact congrArg l (e.injective he)
    · exact (base a he).trans (base b (h.symm.trans he)).symm
  have eq (z) : hk.lift l fac (diskQuotient d Q z) = l z :=
    DFunLike.congr_fun (hk.lift_comp l fac) z
  refine ⟨_,?_,eq⟩
  obtain ⟨z,hz⟩ := hk.surjective p
  exact (congrArg (hk.lift l fac) hz.symm).trans ((eq z).trans (base z hz))

theorem finite_support (a : relativeCube (n+1) A v) :
    ∃ (k : ℕ) (j : Fin k → L.Index), Function.Injective j ∧
      ∀ t, a.val t ∈ A ∨ ∃ i z, characteristic L (j i) z = a.val t := by
  let S : Set L.Index := {i | ∃ z : P202.Cellular.OpenDisk (n+2),
    characteristic L i (P202.Cellular.interiorInclusion _ z) ∈ Set.range a.val}
  have h := finite_indices L (isCompact_range a.val.continuous) S (fun _ hi => hi)
  let := h.fintype
  let e := (Fintype.equivFin S).symm
  refine ⟨_,fun i => (e i).val,Subtype.val_injective.comp e.injective,fun t => ?_⟩
  by_cases ht : a.val t ∈ A
  · exact Or.inl ht
  obtain ⟨u,hu⟩ := L.quotient_map.surjective ⟨a.val t,Set.mem_univ _⟩
  rcases u with x | ⟨j,s⟩
  · have he : x.val = a.val t := congrArg Subtype.val hu
    exact (ht (he ▸ x.property)).elim
  have hj : characteristic L j s = a.val t := congrArg Subtype.val hu
  obtain ⟨z,rfl⟩ := interior_of_not_rim s
    (fun hs => ht (hj ▸ rim_mem L j hs))
  obtain ⟨i,hi⟩ := e.surjective ⟨j,z,t,hj.symm⟩
  exact Or.inr ⟨i,P202.Cellular.interiorInclusion _ z,by dsimp only; rw [hi]; exact hj⟩

theorem kernel_projects (hd : good d) (hQ : C2_6.Spec.presentation Q)
    (hm : HSphereConn.Spec.Model (n+2) Unit _ p (fun _ => {p}ᶜ))
    (Dg : L.Index → relativePi (n+1) A v → ℤ) (hD : ∀ i, detects L d Q v i (Dg i))
    (q : C(X,Z)) (hq : ∀ x : A, q x = o) (b : relativePi (n+1) A v)
    (hb : ∀ i, Dg i b = 0) : project q hq n v b = 1 := by
  classical
  choose f hf hs ht hk using hD
  choose g hg he using descend_disk L hd hQ q hq
  induction b using Quotient.inductionOn with | _ a =>
  obtain ⟨k,j,hj,hcover⟩ := finite_support L a
  let c (i : Fin k) := projectCube (f (j i)) (hf (j i)) a
  let r := projectCube q hq a
  have data (z) : ((∀ i, (c i).val z = p) ∧ r.val z = o) ∨
      ∃ i, (∀ l, l ≠ i → (c l).val z = p) ∧ r.val z = g (j i) ((c i).val z) := by
    let t := (joinCube (n+1)).symm z
    have ec (i) : (c i).val z = f (j i) (a.val t) := rfl
    have er : r.val z = q (a.val t) := rfl
    rcases hcover t with h | ⟨i,w,hw⟩
    · exact Or.inl ⟨fun i => hf (j i) ⟨_,h⟩,hq ⟨_,h⟩⟩
    right
    refine ⟨i,fun l hl => ?_,?_⟩
    · rw [ec,← hw]
      exact ht _ _ (fun h => hl (hj h.symm)) _
    rw [er,ec,← hw,hs,he]
  apply axes_null hm c (fun i => hk _ _ (hb (j i))) _ (fun i => g (j i))
    (fun i => hg _) r
  · intro z h
    rcases data z with h'|⟨i,_,hi⟩
    · exact h'.2
    rw [hi,h,hg]
  · intro z i hi
    rcases data z with h'|⟨l,hl,he'⟩
    · exact (hi (h'.1 i)).elim
    have e : i = l := Classical.byContradiction fun h => hi (hl i h)
    subst l
    exact he'
  · intro z i l hi hl
    rcases data z with h'|⟨m,h,_⟩
    · exact (hi (h'.1 i)).elim
    have e : i = m := Classical.byContradiction fun he => hi (h i he)
    exact e.trans (Classical.byContradiction fun he => hl (h l (Ne.symm he)))

/-- It suffices to detect triviality after collapsing the base. -/
theorem basis_of_collapse [P202.Cellular.CWStructure A]
    (hv : ∀ k : ℕ, k < 2 → P202.Cellular.skeleton A k = {v})
    (hd : good d) [G : Group (relativePi (n+1) A v)] (hG : laws G)
    (q : C(X,Z)) (hq : ∀ x : A, q x = o)
    (hinj : ∀ b, project q hq n v b = 1 → b = constantClass (n+1) A v) :
    ∃ e : relativePi (n+1) A v ≃ (L.Index →₀ ℤ),
      (∀ a b, e (a * b) = e a + e b) ∧
      ∀ i b, represents L v d i b ↔ e b = Finsupp.single i 1 := by
  obtain ⟨y,hm,_⟩ := HSphereConn.sphere (n+2) (by omega)
  obtain ⟨Q,hQ⟩ := (C2_6.degree n y).1
  obtain ⟨e,he,hD⟩ := coordinates L Q hQ hd v hG
  have zero (a : Additive (relativePi (n+1) A v)) (ha : e a = 0) :
      a.toMul = constantClass (n+1) A v := by
    apply hinj
    apply kernel_projects L hd hQ hm _ hD q hq
    intro i
    exact DFunLike.congr_fun ha i
  have inj : Function.Injective e := by
    intro a b h
    apply sub_eq_zero.mp
    apply Additive.toMul.injective
    exact (zero _ (by rw [map_sub,h,sub_self])).trans (zero 0 (map_zero _)).symm
  let E := Additive.ofMul.trans (Equiv.ofBijective e
    ⟨inj,coordinates_surjective L hv hd e he⟩)
  refine ⟨E,fun a b => map_add e (Additive.ofMul a) (Additive.ofMul b),fun i b =>
    ⟨he i b,fun h => ?_⟩⟩
  obtain ⟨c,hc,_⟩ := represents_unique L hv hd i
  have eq : b = c := E.injective (h.trans (he i c hc).symm)
  exact eq.symm ▸ hc

/-! Assemble a relative CW filtration from characteristic maps. The closed-set
test allows the interior part of a disk preimage to be closed by itself,
in particular when the tested set misses every later cell. -/
namespace Family
open Set P202.Cellular
open private casesDisk from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact

def stage (B : Set X) {J : ℕ → Type u} (f : ∀ m, J m → C(Disk m,X)) (m : ℕ) :
    Set X := B ∪ {x | ∃ k < m, ∃ i z, f k i (interiorInclusion k z) = x}

structure Data (X : Type u) [TopologicalSpace X] (B : Set X) where
  J : ℕ → Type u
  f : ∀ m, J m → C(Disk m,X)
  fresh : ∀ m i z, f m i (interiorInclusion _ z) ∉ B
  unique : ∀ m i z k j w, f m i (interiorInclusion _ z) = f k j (interiorInclusion _ w) →
    (⟨m,i,z⟩ : Σ m, J m × OpenDisk m) = ⟨k,j,w⟩
  rim : ∀ m i z, f m i (boundaryInclusion _ z) ∈ stage B f m
  cover : ∀ x, x ∈ B ∨ ∃ m i z, f m i (interiorInclusion _ z) = x
  closed : ∀ F : Set X, IsClosed ((Subtype.val : ↥B → X) ⁻¹' F) →
    (∀ m i, IsClosed (f m i ⁻¹' F) ∨ IsClosed (range (interiorInclusion m) ∩ f m i ⁻¹' F)) → IsClosed F

variable {B : Set X} (R : Data X B)
abbrev S := stage B R.f

theorem mono : Monotone (S R) := by
  rintro m k h x (hx|⟨l,hl,i,z,e⟩)
  · exact Or.inl hx
  exact Or.inr ⟨l,lt_of_lt_of_le hl h,i,z,e⟩

theorem later {m k : ℕ} {i : R.J m} {z : OpenDisk m}
    (h : R.f m i (interiorInclusion _ z) ∈ S R k) : m < k := by
  rcases h with h|⟨l,hl,j,w,e⟩
  · exact (R.fresh _ _ _ h).elim
  exact (show l = m from congrArg Sigma.fst (R.unique _ _ _ _ _ _ e)) ▸ hl


theorem disk_mem (m) (i : R.J m) (z : Disk m) : R.f m i z ∈ S R (m+1) := by
  rcases casesDisk z with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact Or.inr ⟨m,m.lt_succ_self,i,x,rfl⟩
  · exact mono R m.le_succ (R.rim _ _ _)

def layer (m : ℕ) : CellAttachment (S R m) (S R (m+1)) m := by
  let le := mono R m.le_succ
  let d (i : R.J m) : C(Disk m,S R (m+1)) :=
    ⟨fun z => ⟨_,disk_mem R m i z⟩,(R.f m i).continuous.subtype_mk _⟩
  refine ⟨le,R.J m,fun i => ⟨fun z => ⟨_, R.rim m i z⟩,
    ((R.f m i).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩,
    d,fun _ _ => rfl,?_,?_,?_⟩
  · rintro ⟨i,z⟩ ⟨j,w⟩ h
    exact eq_of_heq (Sigma.mk.inj (R.unique m i z m j w (congrArg Subtype.val h))).2
  · exact fun i z h => (lt_irrefl m) (later R (m := m) (i := i) (z := z) h)
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · intro x
    by_cases h : x.val ∈ S R m
    · exact ⟨Sum.inl ⟨_,h⟩,Subtype.ext rfl⟩
    obtain ⟨k,hk,i,z,e⟩ := x.property.resolve_left (fun hx => h (Or.inl hx))
    have eq : k = m := by
      by_contra ne
      exact h (Or.inr ⟨k,by omega,i,z,e⟩)
    subst k
    exact ⟨Sum.inr ⟨i,interiorInclusion _ z⟩,Subtype.ext e⟩
  intro F
  constructor
  · exact fun h => h.preimage (continuous_sum_dom.mpr
      ⟨continuous_subtype_val.subtype_mk _,continuous_sigma fun i => (d i).continuous⟩)
  intro h
  let U : Set X := Subtype.val '' F
  have hu : (Subtype.val : ↥(S R (m+1)) → X) ⁻¹' U = F :=
    preimage_image_eq _ Subtype.val_injective
  suffices IsClosed U by rw [← hu]; exact this.preimage continuous_subtype_val
  have old : IsClosed (Set.inclusion le ⁻¹' F) := h.preimage continuous_inl
  rw [← hu] at old
  apply R.closed
  · exact old.preimage (show Continuous (fun b : B => (⟨b.val,Or.inl b.property⟩ : S R m))
      from continuous_subtype_val.subtype_mk _)
  intro k i
  rcases lt_trichotomy k m with hk|rfl|hk
  · left
    let g : Disk k → S R m := fun z => ⟨_,mono R hk (disk_mem R _ i z)⟩
    exact old.preimage (show Continuous g from (R.f _ i).continuous.subtype_mk _)
  · left
    have hi : IsClosed (d i ⁻¹' F) := h.preimage (continuous_inr.comp (continuous_sigmaMk (σ := fun _ : R.J k => ↥(Disk k)) (i := i)))
    rw [← hu] at hi
    exact hi
  right
  suffices range (interiorInclusion k) ∩ R.f k i ⁻¹' U = ∅ by rw [this]; exact isClosed_empty
  apply eq_empty_of_forall_notMem
  rintro _ ⟨⟨z,rfl⟩,x,_,hx⟩
  have hm : R.f k i (interiorInclusion _ z) ∈ S R (m+1) := hx ▸ x.property
  exact not_lt_of_ge hk (later R hm)

def build : RelativeCWAttachment X B where
  stage := S R
  initial := by ext; simp [S,stage]
  layer := layer R
  exhaustive := by
    apply eq_univ_of_forall
    intro x
    rcases R.cover x with h|⟨m,i,z,rfl⟩
    · exact mem_iUnion.mpr ⟨0,Or.inl h⟩
    exact mem_iUnion.mpr ⟨m+1,disk_mem R _ _ _⟩
  final_topology := by
    intro F
    refine ⟨fun h _ => h.preimage continuous_subtype_val,fun h => R.closed F ?_ ?_⟩
    · exact (h 0).preimage (show Continuous (fun b : B => (⟨b.val,Or.inl b.property⟩ : S R 0))
        from continuous_subtype_val.subtype_mk _)
    exact fun m i => Or.inl ((h (m+1)).preimage (show Continuous
      (fun z => (⟨_,disk_mem R m i z⟩ : S R (m+1))) from (R.f m i).continuous.subtype_mk _))
end Family

namespace Cone
open Set P202.Cellular
open private casesDisk RelativeCWAttachment.closedByStages RelativeCWAttachment.lower RelativeCWAttachment.nextStage RelativeCWAttachment.old from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelCompact
open RelativeCWAttachment
variable {Y V : Type u} [TopologicalSpace Y] [TopologicalSpace V] {B : Set Y}

/-- The two maps into the pushout. The second space will be the cylinder,
with both ends and the vertex line attached to the base of the first. -/
structure Join (A : Set X) (B : Set Y) (V : Type u) [TopologicalSpace V] where
  i : C(X,V)
  j : C(Y,V)
  embed : IsEmbedding i
  base : ∀ b : B, j b ∈ i '' A
  disj : ∀ y, y ∉ B → j y ∉ range i
  inj : ∀ y, y ∉ B → ∀ z, j y = j z → y = z
  cover : ∀ v, v ∈ range i ∨ v ∈ range j
  closed : ∀ F : Set V, IsClosed (i ⁻¹' F) → IsClosed (j ⁻¹' F) → IsClosed F

variable (R : RelativeCWAttachment Y B) (P : Join A B V)

inductive Tag : ℕ → Type u
| disk (i : L.Index) : Tag (n+2)
| prism (m : ℕ) (i : (R.layer m).Index) : Tag m

def chart : ∀ m, Tag L R m → C(Disk m,V)
  | _, .disk i => P.i.comp (Spec.characteristic L i)
  | _, .prism m i => P.j.comp ⟨_,continuous_subtype_val.comp ((R.layer m).disk i).continuous⟩

theorem outside (m) (i : (R.layer m).Index) (z : OpenDisk m) :
    R.chart ⟨m,i⟩ (interiorInclusion _ z) ∉ B := by
  intro h
  have h0 : B ⊆ R.stage 0 := R.initial.ge
  exact Nat.not_lt_zero m (RelativeCWAttachment.lower R (c := ⟨m,i⟩) ⟨z,rfl⟩ (h0 h))

theorem freshChart (m) (i : Tag L R m) (z : OpenDisk m) :
    chart L R P m i (interiorInclusion _ z) ∉ P.i '' A := by
  cases i with
  | disk i =>
    rintro ⟨x,hx,he⟩
    have h : x = Spec.characteristic L i (interiorInclusion _ z) := P.embed.injective he
    exact L.interior_new i z (show Spec.characteristic L i _ ∈ A from h ▸ hx)
  | prism m i =>
    exact fun h => P.disj _ (outside R _ i z) (image_subset_range _ _ h)

theorem uniqueChart (m) (i : Tag L R m) (z : OpenDisk m) (k) (j : Tag L R k)
    (w : OpenDisk k) (h : chart L R P m i (interiorInclusion _ z) =
      chart L R P k j (interiorInclusion _ w)) :
    (⟨m,i,z⟩ : Σ m, Tag L R m × OpenDisk m) = ⟨k,j,w⟩ := by
  cases i <;> cases j
  · rename_i i j
    have e : (i,z) = (j,w) := L.interior_distinct (Subtype.ext (P.embed.injective h))
    cases e
    rfl
  · rename_i i j
    exact (P.disj _ (outside R k j w) ⟨Spec.characteristic L i (interiorInclusion _ z),h⟩).elim
  · rename_i i j
    exact (P.disj _ (outside R m i z) ⟨Spec.characteristic L j (interiorInclusion _ w),h.symm⟩).elim
  · rename_i i j
    have e : R.chart ⟨m,i⟩ (interiorInclusion _ z) = R.chart ⟨k,j⟩ (interiorInclusion _ w) :=
      P.inj _ (outside R m i z) _ h
    have eq : m = k := by
      have a : m < k+1 := RelativeCWAttachment.lower R (c := ⟨m,i⟩) ⟨z,e⟩ (RelativeCWAttachment.nextStage R (c := ⟨k,j⟩) ⟨w,rfl⟩)
      have b : k < m+1 := RelativeCWAttachment.lower R (c := ⟨k,j⟩) ⟨w,e.symm⟩ (RelativeCWAttachment.nextStage R (c := ⟨m,i⟩) ⟨z,rfl⟩)
      omega
    subst k
    have eq : (i,z) = (j,w) := (R.layer m).interior_distinct (Subtype.ext e)
    cases eq
    rfl

theorem prior (m) {y : Y} (hy : y ∈ R.stage m) :
    y ∈ B ∨ ∃ k < m, ∃ i : (R.layer k).Index, ∃ z,
      R.chart ⟨k,i⟩ (interiorInclusion _ z) = y := by
  induction m with
  | zero => exact Or.inl (R.initial ▸ hy)
  | succ m ih =>
    obtain ⟨u,h⟩ := (R.layer m).quotient_map.surjective ⟨y,hy⟩
    by_cases ho : y ∈ R.stage m
    · exact (ih ho).imp_right fun ⟨k,hk,e⟩ => ⟨k,by omega,e⟩
    rcases u with x|⟨i,z⟩
    · have e : x.val = y := congrArg Subtype.val h
      exact (ho (e ▸ x.property)).elim
    have e : R.chart ⟨m,i⟩ z = y := congrArg Subtype.val h
    rcases casesDisk z with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact Or.inr ⟨m,by omega,i,t,e⟩
    exact (ho (e ▸ RelativeCWAttachment.old R ⟨m,i⟩ t)).elim

theorem chartClosed (F : Set V) (ha : IsClosed ((Subtype.val : ↥(P.i '' A) → V) ⁻¹' F))
    (hc : ∀ m i, IsClosed (chart L R P m i ⁻¹' F) ∨
      IsClosed (range (interiorInclusion m) ∩ chart L R P m i ⁻¹' F)) : IsClosed F := by
  apply P.closed
  · have hb : IsClosed ((Subtype.val : ↥A → X) ⁻¹' (P.i ⁻¹' F)) :=
      ha.preimage (show Continuous (fun x : A => (⟨P.i x,mem_image_of_mem _ x.property⟩ : P.i '' A))
        from (P.i.continuous.comp continuous_subtype_val).subtype_mk _)
    suffices h : IsClosed ((Subtype.val : ↥(univ : Set X) → X) ⁻¹' (P.i ⁻¹' F)) from
      h.preimage (show Continuous (fun x : X => (⟨x,mem_univ _⟩ : (univ : Set X)))
        from continuous_id.subtype_mk _)
    apply L.quotient_map.isClosed_preimage.mp
    apply isClosed_sum_iff.mpr
    refine ⟨hb,isClosed_sigma_iff.mpr fun i => ?_⟩
    change IsClosed (chart L R P _ (.disk i) ⁻¹' F)
    rcases hc _ (.disk i) with h|h
    · exact h
    have : CompactSpace (Sphere (n+2)) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hb' := ((hb.preimage (L.attach i).continuous).isCompact.image
      (show Continuous (boundaryInclusion (n+2)) from continuous_subtype_val.subtype_mk _)).isClosed
    have eb (z) : chart L R P _ (.disk i) (boundaryInclusion _ z) = P.i (L.attach i z) :=
      congrArg P.i (congrArg Subtype.val (L.boundary i z))
    convert h.union hb' using 1
    ext z
    constructor
    · intro hz
      rcases casesDisk z with ⟨t,ht⟩|⟨t,rfl⟩
      · exact Or.inl ⟨⟨t,ht⟩,hz⟩
      · exact Or.inr ⟨t,by change P.i (L.attach i t) ∈ F; rw [← eb]; exact hz,rfl⟩
    · rintro (⟨_,h⟩|⟨t,ht,rfl⟩)
      · exact h
      change chart L R P _ (.disk i) (boundaryInclusion _ t) ∈ F
      rw [eb]
      exact ht
  · apply RelativeCWAttachment.closedByStages R
    · exact ha.preimage (show Continuous (fun x : B => (⟨P.j x,P.base x⟩ : P.i '' A))
        from (P.j.continuous.comp continuous_subtype_val).subtype_mk _)
    exact fun c => hc _ (.prism c.1 c.2)

theorem side (i : L.Index) (z : Sphere (n+2)) :
    chart L R P _ (.disk i) (boundaryInclusion _ z) ∈ P.i '' A :=
  mem_image_of_mem _ (rim_mem L i (show boundaryInclusion _ z ∈ rim _ from z.property))

def family : Family.Data V (P.i '' A) where
  J := Tag L R
  f := chart L R P
  fresh := freshChart L R P
  unique := uniqueChart L R P
  closed := chartClosed L R P
  rim := by
    intro m i z
    cases i with
    | disk i => exact Or.inl (side L R P i z)
    | prism m i =>
      rcases prior R m (RelativeCWAttachment.old R ⟨m,i⟩ z) with h|⟨k,hk,j,w,e⟩
      · exact Or.inl (P.base ⟨_,h⟩)
      · exact Or.inr ⟨k,hk,.prism k j,w,congrArg P.j e⟩
  cover := by
    intro x
    rcases P.cover x with ⟨a,rfl⟩|⟨b,rfl⟩
    · obtain ⟨u,h⟩ := L.quotient_map.surjective ⟨a,mem_univ _⟩
      rcases u with c|⟨i,z⟩
      · exact Or.inl ⟨c.val,c.property,congrArg P.i (congrArg Subtype.val h)⟩
      have e : Spec.characteristic L i z = a := congrArg Subtype.val h
      subst a
      rcases casesDisk z with ⟨w,rfl⟩|⟨w,rfl⟩
      · exact Or.inr ⟨_,.disk i,w,rfl⟩
      exact Or.inl (side L R P i w)
    · obtain ⟨m,hm⟩ := mem_iUnion.mp (show b ∈ ⋃ m,R.stage m by rw [R.exhaustive];trivial)
      rcases prior R m hm with h|⟨k,_,i,z,e⟩
      · exact Or.inl (P.base ⟨_,h⟩)
      exact Or.inr ⟨k,.prism k i,z,congrArg P.j e⟩

abbrev combined := Family.build (family L R P)

def left : (combined L R P).Label → Prop
  | ⟨_, .disk _⟩ => True
  | ⟨_, .prism _ _⟩ => False

theorem inLeft (x : X) : P.i x ∈ (combined L R P).part (left L R P) := by
  rcases (family L R P).cover (P.i x) with h|⟨m,i,z,e⟩
  · exact Or.inl h
  change Tag L R m at i
  cases i with
  | disk i => exact Or.inr (mem_iUnion₂.mpr ⟨⟨_,.disk i⟩,trivial,z,e⟩)
  | prism m i => exact (P.disj _ (outside R m i z) ⟨x,e.symm⟩).elim

theorem leftRange : (combined L R P).part (left L R P) = range P.i := by
  apply Subset.antisymm _ (range_subset_iff.mpr (inLeft L R P))
  rintro x (h|h)
  · exact image_subset_range _ _ h
  obtain ⟨⟨m,i⟩,hi,z,rfl⟩ := mem_iUnion₂.mp h
  change Tag L R m at i
  cases i with
  | disk i => exact ⟨Spec.characteristic L i (interiorInclusion _ z),rfl⟩
  | prism m i => exact (show False from hi).elim

theorem inRight (y : Y) : P.j y ∈ (combined L R P).part (left L R P)ᶜ := by
  obtain ⟨m,hm⟩ := mem_iUnion.mp (show y ∈ ⋃ m,R.stage m by rw [R.exhaustive];trivial)
  rcases prior R m hm with h|⟨k,_,i,z,e⟩
  · exact Or.inl (P.base ⟨_,h⟩)
  exact Or.inr (mem_iUnion₂.mpr ⟨⟨_,.prism k i⟩,fun h => h,z,congrArg P.j e⟩)

theorem stableLeft : (combined L R P).stable (left L R P) := by
  rintro ⟨m,i⟩ h z
  change Tag L R m at i
  cases i with
  | disk i => exact Or.inl (side L R P i z)
  | prism m i => exact (show False from h).elim

theorem stableRight : (combined L R P).stable (left L R P)ᶜ := by
  rintro ⟨m,i⟩ h z
  change Tag L R m at i
  cases i with
  | disk i => exact (h trivial).elim
  | prism m i => exact inRight L R P (R.chart ⟨m,i⟩ (boundaryInclusion _ z))

abbrev right := (combined L R P).part (left L R P)ᶜ

theorem baseRight : MapsTo P.i A (right L R P) :=
  fun _ h => Or.inl (mem_image_of_mem _ h)

theorem injective (v : A) (hdim : ∀ m, (R.layer m).Index → 3 ≤ m) :
    Function.Injective (induced (n+1) P.i (baseRight L R P)
      (x := v) (y := ⟨_,baseRight L R P v.property⟩) rfl) := by
  let C := combined L R P
  let W : Set C.Label := left L R P
  let a : P.i '' A := ⟨P.i v,mem_image_of_mem _ v.property⟩
  have hW : ∀ b ∈ W, b.1 = n+2 := by
    rintro ⟨m,i⟩ h
    change Tag L R m at i
    cases i with
    | disk => rfl
    | prism => exact (show False from h).elim
  have hT : ∀ b ∉ W, 3 ≤ b.1 := by
    rintro ⟨m,i⟩ h
    change Tag L R m at i
    cases i with
    | disk => exact (h trivial).elim
    | prism m i => exact hdim m i
  have hinj := (cellularExcision C W a (n+2) 3 (by omega) (by decide)
    (stableLeft L R P) (stableRight L R P) hW hT (n+1)).2 (by omega)
  let D : Set (C.part W) := Subtype.val ⁻¹' (P.i '' A)
  let w : D := ⟨⟨a.val,Or.inl a.property⟩,a.property⟩
  let i : C(X,C.part W) := ⟨fun x => ⟨_,inLeft L R P x⟩,P.i.continuous.subtype_mk _⟩
  have hi : MapsTo i A D := fun _ h => mem_image_of_mem _ h
  have hr (x : C.part W) : ∃ y, P.i y = x.val := (leftRange L R P).le x.property
  choose g hg using hr
  have cg : Continuous g := P.embed.continuous_iff.mpr (by
    rw [show P.i ∘ g = Subtype.val from funext hg]
    exact continuous_subtype_val)
  let r : C(C.part W,X) := ⟨g,cg⟩
  have gi (x) : r (i x) = x := P.embed.injective (hg _)
  have hgi : MapsTo r D A := by
    rintro x ⟨y,hy,he⟩
    have eq : y = r x := P.embed.injective (he.trans (hg x).symm)
    exact eq ▸ hy
  let f := induced (n+1) i hi (x := v) (y := w) rfl
  have fac (b : relativePi (n+1) A v) :
      C.excisionMap W a (n+1) (f b) = induced (n+1) P.i (baseRight L R P)
        (x := v) (y := ⟨_,baseRight L R P v.property⟩) rfl b := by
    induction b using Quotient.inductionOn with | _ b => rfl
  have inv (b : relativePi (n+1) A v) :
      induced (n+1) r hgi (x := w) (y := v) (gi v) (f b) = b := by
    induction b using Quotient.inductionOn with | _ b =>
    apply congrArg (Quotient.mk (relativeSetoid (n+1) A v))
    exact Subtype.ext (ContinuousMap.ext fun z => gi (b.val z))
  intro b c h
  have eq := hinj ((fac b).trans (h.trans (fac c).symm))
  rw [← inv b,← inv c,eq]

end Cone

namespace Cone
open Set P202.Cellular
open scoped unitInterval
variable {Y V : Type u} [TopologicalSpace Y] [TopologicalSpace V] {B : Set Y}
  (R : RelativeCWAttachment Y B) (P : Join A B V)

include L in
theorem extension (i : C(X,V)) (c : C(A,C(I,V))) (hc : ∀ a : A, c a 0 = i a) :
    ∃ H : C(X,C(I,V)), (∀ x, H x 0 = i x) ∧ ∀ a : A, H a = c a := by
  have ext (j : L.Index) := P202.Topology.HomotopyExtension.diskHomotopyExtension (n+2)
    (i.comp (Spec.characteristic L j)) (c.comp (L.attach j)).uncurry
    (fun z => (hc _).trans (congrArg i (congrArg Subtype.val (L.boundary j z)).symm))
  choose g h0 he using ext
  obtain ⟨H,hH,hg⟩ := glueAlong L c (fun j => (g j).curry) (by
    intro j z hz
    let t : Sphere (n+2) := ⟨z.val,hz⟩
    have e : L.attach j t = (⟨_,rim_mem L j hz⟩ : A) :=
      Subtype.ext (congrArg Subtype.val (L.boundary j t)).symm
    rw [← e]
    exact ContinuousMap.ext (he j t))
  refine ⟨H,fun x => ?_,hH⟩
  obtain ⟨u,h⟩ := L.quotient_map.surjective ⟨x,mem_univ _⟩
  rcases u with a|⟨j,z⟩
  · have e : a.val = x := congrArg Subtype.val h
    rw [← e,hH,hc]
  · have e : Spec.characteristic L j z = x := congrArg Subtype.val h
    rw [← e,hg]
    exact h0 j z

theorem detect (v : A) (hdim : ∀ m, (R.layer m).Index → 3 ≤ m)
    (c : C(A,C(I,V))) (hc : ∀ a : A, c a 0 = P.i a)
    (h1 : ∀ a, c a 1 = P.i v) (hv : ∀ t, c v t = P.i v)
    (hr : ∀ a t, c a t ∈ right L R P) :
    ∃ (q : C(X,V)) (hq : ∀ a : A, q a = P.i v),
      ∀ b, project q hq n v b = 1 → b = constantClass (n+1) A v := by
  obtain ⟨H,h0,he⟩ := extension L P.i c hc
  let q : C(X,V) := ⟨fun x => H x 1, H.uncurry.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hq (a : A) : q a = P.i v := by change H a 1 = _; rw [he,h1]
  refine ⟨q,hq,?_⟩
  intro b
  induction b using Quotient.inductionOn with | _ a =>
  intro h
  apply injective L R P v hdim
  let x : right L R P := ⟨_,baseRight L R P v.property⟩
  have hs : MapsTo q A (right L R P) := fun z hz => (hq ⟨z,hz⟩).symm ▸ x.property
  let b : relativeCube (n+1) (right L R P) x :=
    ⟨q.comp a.val,admissible_comp q hs (x := v) (y := x) (hq v) a.property⟩
  refine Eq.trans (b := cls b) ?_ ?_
  · apply Quotient.sound
    change ContinuousMap.HomotopicWith (P.i.comp a.val) b.val (admissible _ _ x)
    refine ⟨{
      toFun := fun z => H (a.val z.2) z.1
      continuous_toFun := H.uncurry.continuous.comp
        ((a.val.continuous.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun z => h0 _
      map_one_left := fun _ => rfl
      prop' := ?_ }⟩
    intro t
    constructor
    · intro z hz
      change H (a.val z) t = P.i v
      rw [a.property.1 z hz,he,hv]
    · intro z hz
      let y : A := ⟨_,a.property.2 hz⟩
      change H y t ∈ right L R P
      rw [he]
      exact hr _ _
  · have e : b = C1_2.restrictCube x (projectCube q hq a) :=
      Subtype.ext (ContinuousMap.ext fun t => (project_snoc q hq a t).symm)
    rw [e]
    change C1_2.inc (n+1) (right L R P) x (cubeClass (projectCube q hq a)) =
      C1_2.inc (n+1) (right L R P) x (cubeClass GenLoop.const)
    exact congrArg _ (h.trans (C1_1.operations.1 (n+1) V (P.i v)).2.1.symm)

theorem pushout (hB : IsClosed B) (p : C(B,A)) :
    ∃ (U : Type u) (_ : TopologicalSpace U) (D : Join A B U),
      ∀ b : B, D.j b = D.i (p b) := by
  classical
  let normal : X ⊕ Y → X ⊕ Y := Sum.elim Sum.inl
    (fun y => if h : y ∈ B then Sum.inl (p ⟨y,h⟩).val else Sum.inr y)
  let r := Setoid.ker normal
  let U := Quotient r
  let q : X ⊕ Y → U := Quotient.mk r
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  let i : C(X,U) := ⟨q ∘ Sum.inl,hq.continuous.comp continuous_inl⟩
  let j : C(Y,U) := ⟨q ∘ Sum.inr,hq.continuous.comp continuous_inr⟩
  have eq (b : B) : j b = i (p b) := by
    apply Quotient.sound
    change normal (Sum.inr b.val) = normal (Sum.inl (p b).val)
    simp [normal,b.property]
  have inj : Function.Injective i := fun _ _ e => Sum.inl.inj
    (show (Sum.inl _ : X ⊕ Y) = Sum.inl _ from Quotient.exact e)
  have disj (y : Y) (hy : y ∉ B) : j y ∉ range i := by
    rintro ⟨x,h⟩
    have e : normal (Sum.inl x) = normal (Sum.inr y) := Quotient.exact h
    simp [normal,hy] at e
  have inj' (y : Y) (hy : y ∉ B) (z : Y) (h : j y = j z) : y = z := by
    have e : normal (Sum.inr y) = normal (Sum.inr z) := Quotient.exact h
    by_cases hz : z ∈ B <;> simp [normal,hy,hz] at e
    exact e
  have closed (F : Set U) (hi : IsClosed (i ⁻¹' F)) (hj : IsClosed (j ⁻¹' F)) :
      IsClosed F := hq.isClosed_preimage.mp (isClosed_sum_iff.mpr ⟨hi,hj⟩)
  have cl : IsClosedMap i := by
    intro S hS
    apply closed
    · rwa [preimage_image_eq _ inj]
    have e : j ⁻¹' (i '' S) = Subtype.val '' ((fun b : B => (p b).val) ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨x,hx,h⟩
        have hy : y ∈ B := Classical.byContradiction fun h' => disj y h' ⟨x,h⟩
        have hx' : x = (p ⟨y,hy⟩).val := inj (h.trans (eq ⟨y,hy⟩))
        exact ⟨⟨y,hy⟩,show (p ⟨y,hy⟩).val ∈ S from hx' ▸ hx,rfl⟩
      · rintro ⟨b,hb,rfl⟩
        exact ⟨_,hb,(eq b).symm⟩
    rw [e]
    exact hB.isClosedMap_subtype_val _ (hS.preimage (continuous_subtype_val.comp p.continuous))
  refine ⟨U,inferInstance,⟨i,j,
    (IsClosedEmbedding.of_continuous_injective_isClosedMap i.continuous inj cl).isEmbedding,
    fun b => ⟨_,(p b).property,(eq b).symm⟩,disj,inj',?_,closed⟩,eq⟩
  intro z
  obtain ⟨x,rfl⟩ := hq.surjective z
  cases x with
  | inl x => exact Or.inl ⟨x,rfl⟩
  | inr y => exact Or.inr ⟨y,rfl⟩

open private CWTopology.skeletonPair from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology

def boundarySet (v : A) : Set (I × A) := {z | z.1 ∈ ({0,1} : Set I) ∨ z.2 = v}

/-- The cylinder relative to both ends and the vertex line has no cells
below degree three, since the 1-skeleton of the base is a single point. -/
theorem cylinder [CWStructure A] (hv : ∀ k : ℕ, k < 2 → skeleton A k = {v}) :
    IsClosed (boundarySet v) ∧ ∃ R : RelativeCWAttachment (I × A) (boundarySet v),
      ∀ m, (R.layer m).Index → 3 ≤ m := by
  obtain ⟨C,hC⟩ := CWTopology.skeletonPair A 2
  have he : C.carrier = {v} :=
    hC.trans ((P202.Topology.skeletonIndexing 1).symm.trans (hv 1 (by decide)))
  obtain ⟨cw,hs,sub⟩ := HCells.prism A
  let := cw
  obtain ⟨D,hD⟩ := sub C {0,1} Subset.rfl
  have eq : D.carrier = boundarySet v := by rw [hD,he]; rfl
  rw [← eq]
  obtain ⟨R,hR,_⟩ := CWTopology.relativeStages D
  refine ⟨CWTopology.closed D,R,?_⟩
  have h3 : R.stage 3 ⊆ D.carrier := by
    rw [hR,← P202.Topology.skeletonIndexing 2,hs]
    apply union_subset Subset.rfl
    rintro ⟨t,a⟩ (h|h)
    · exact eq.ge (Or.inl h.1)
    · have h' : a ∈ skeleton A ((1 : ℕ) : ℤ) := h.2
      rw [hv 1 (by decide)] at h'
      exact eq.ge (Or.inr h')
  intro m i
  by_contra! hm
  let z : OpenDisk m := ⟨0,by simp⟩
  have h := (monotone_nat_of_le_succ (f := R.stage) (fun k => (R.layer k).le)) (show m+1 ≤ 3 from hm)
    (((R.layer m).disk i (interiorInclusion _ z)).property)
  exact outside R m i z (h3 h)

def ends [CWStructure A] (v : A) : C(↥(boundarySet v), A) where
  toFun b := if b.val.1 = 1 then v else b.val.2
  continuous_toFun := by
    apply continuous_iff_isClosed.mpr
    intro F hF
    let t (b : boundarySet v) := b.val.1
    let a (b : boundarySet v) := b.val.2
    have ct : Continuous t := continuous_subtype_val.fst
    have ca : Continuous a := continuous_subtype_val.snd
    have e : (fun b : boundarySet v => if b.val.1 = 1 then v else b.val.2) ⁻¹' F =
        (({b | t b = 0} ∪ {b | a b = v}) ∩ a ⁻¹' F) ∪
        ({b | t b = 1} ∩ (fun _ => v) ⁻¹' F) := by
      ext b
      change (if t b = 1 then v else a b) ∈ F ↔
        ((t b = 0 ∨ a b = v) ∧ a b ∈ F) ∨ (t b = 1 ∧ v ∈ F)
      have hb : (t b = 0 ∨ t b = 1) ∨ a b = v := b.property
      by_cases h : t b = 1
      · simp only [h,one_ne_zero,false_or,true_and]
        exact ⟨Or.inr,fun H => H.elim (fun ⟨e,he⟩ => e ▸ he) id⟩
      · rw [ite_eq_right h]
        tauto
    rw [e]
    exact (((isClosed_eq ct continuous_const).union
      (isClosed_eq ca continuous_const)).inter (hF.preimage ca)).union
      ((isClosed_eq ct continuous_const).inter (hF.preimage continuous_const))

end Cone

theorem layer : Spec.layer.{u} := by
  intro X _ A _ v hv n L d hd G
  let := G
  intro hG
  obtain ⟨hc,R,hR⟩ := Cone.cylinder hv
  obtain ⟨V,t,P,hP⟩ := Cone.pushout hc (Cone.ends v)
  let := t
  let c := (P.j.comp (⟨Prod.swap,continuous_swap⟩ : C(↥A × unitInterval, unitInterval × ↥A))).curry
  have h0 (a : A) : c a 0 = P.i a := by
    let b : Cone.boundarySet v := ⟨(0,a),Or.inl (Or.inl rfl)⟩
    exact (hP b).trans (congrArg (fun x : A => P.i x)
      (show Cone.ends v b = a by simp [Cone.ends,b]))
  have h1 (a : A) : c a 1 = P.i v := by
    let b : Cone.boundarySet v := ⟨(1,a),Or.inl (Or.inr rfl)⟩
    exact (hP b).trans (congrArg (fun x : A => P.i x)
      (show Cone.ends v b = v by simp [Cone.ends,b]))
  have fixed (s) : c v s = P.i v := by
    let b : Cone.boundarySet v := ⟨(s,v),Or.inr rfl⟩
    exact (hP b).trans (congrArg (fun x : A => P.i x)
      (show Cone.ends v b = v by simp [Cone.ends,b]))
  obtain ⟨q,hq,hinj⟩ := Cone.detect L R P v hR c h0 h1 fixed
    (fun a s => Cone.inRight L R P (s,a))
  exact basis_of_collapse L hv hd hG q hq hinj

end JointTopology.Homotopy.HHureLayer
