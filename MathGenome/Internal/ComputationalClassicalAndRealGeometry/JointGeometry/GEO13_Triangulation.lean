import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Stack
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StackGluing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Triangulation

namespace JointGeometry.GEO13

open Set
open Specs.JointGeometry.GEO13_Triangulation

noncomputable section

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}
private local instance triangulationFieldTopology : TopologicalSpace F := Preorder.topology F
private local instance triangulationFieldOrderTopology : OrderTopology F := ⟨rfl⟩

open private squash stretch squash_mem stretch_squash squash_stretch continuous_squash
  continuous_stretch_comp scalar_squash scalar_coord definable_restrict_map
  definable_inverse_graph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private dCongr dAnd dPull dEx from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dClosure from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaceLimits

private theorem definable_graph_image {n m : ℕ} {A : Set (Fin n → F)}
    {f : A → Fin m → F} (hf : DefinableMap E f) : Definable E (range f) := by
  have h := dEx (dPull hf (@Sum.swap (Fin n) (Fin m)))
  apply dCongr h
  intro y
  change (∃ x : A, f x = y) ↔
    ∃ x : Fin n → F, ∃ a : A, x = a.val ∧ y = f a
  exact ⟨fun ⟨x, e⟩ => ⟨x.val, x, rfl, e.symm⟩,
    fun ⟨_, a, _, e⟩ => ⟨a, e.symm⟩⟩

private def compactify {n : ℕ} (x : Fin n → F) : Fin n → F :=
  fun i => squash (x i)

private theorem compactify_image_definable {n : ℕ} {A : Set (Fin n → F)}
    (hA : Definable E A) : Definable E (compactify '' A) := by
  have hmap : DefinableMap E (fun x : A => compactify x.val) :=
    definable_restrict_map hA (fun i => scalar_squash (scalar_coord i))
  exact dCongr (definable_graph_image hmap) (fun y =>
    ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩, fun ⟨x, e⟩ => ⟨x.val, x.property, e⟩⟩)

private def compactification {n : ℕ} (A : Set (Fin n → F)) :
    CoordinateHomeomorph A (compactify '' A) where
  toFun x := ⟨compactify x.val, mem_image_of_mem _ x.property⟩
  invFun y := ⟨fun i => stretch (y.val i), by
    obtain ⟨x, hx, e⟩ := y.property
    change (fun i => stretch (y.val i)) ∈ A
    rw [← e]
    simpa [compactify, stretch_squash] using hx⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact stretch_squash (x.val i)
  right_inv y := by
    apply Subtype.ext
    obtain ⟨x, hx, e⟩ := y.property
    funext i
    change squash (stretch (y.val i)) = y.val i
    rw [← e]
    simp [compactify, stretch_squash]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_squash.comp ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_stretch_comp (f := fun y : compactify '' A => y.val i)
    · exact (continuous_apply i).comp continuous_subtype_val
    · intro y
      obtain ⟨x, hx, e⟩ := y.property
      change y.val i ∈ Ioo 0 1
      rw [← e]
      exact squash_mem (x i)

private theorem compactification_definable {n : ℕ} {A : Set (Fin n → F)} (hA : Definable E A) :
    DefinableMap E (fun x : A => (compactification A x).val) :=
  definable_restrict_map hA (fun i => scalar_squash (scalar_coord i))


private def restrictChart {n m : ℕ} {D S : Set (Fin n → F)} {A T : Set (Fin m → F)}
    (h : CoordinateHomeomorph D A) (hSD : S ⊆ D) (hTA : T ⊆ A)
    (hm : ∀ x : D, x.val ∈ S ↔ (h x).val ∈ T) :
    CoordinateHomeomorph S T where
  toFun x := ⟨(h ⟨x.val, hSD x.property⟩).val, (hm _).mp x.property⟩
  invFun y := ⟨(h.symm ⟨y.val, hTA y.property⟩).val, (hm _).mpr (by simp [y.property])⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp
  continuous_toFun := (h.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_val.subtype_mk _
  continuous_invFun :=
    (h.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_val.subtype_mk _

private theorem definable_restrict_graph {n m : ℕ} {A S : Set (Fin n → F)} (hSA : S ⊆ A)
    {f : A → Fin m → F} (hf : DefinableMap E f) (hS : Definable E S) :
    DefinableMap E (fun x : S => f ⟨x.val, hSA x.property⟩) := by
  apply dCongr (dAnd hf (dPull hS (Sum.inl : Fin n → Fin n ⊕ Fin m)))
  intro z
  change (∃ x : S, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = f ⟨x.val, hSA x.property⟩) ↔
    (∃ x : A, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = f x) ∧ z ∘ Sum.inl ∈ S
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨⟨⟨x.val, hSA x.property⟩, hx, hy⟩, hx.symm ▸ x.property⟩
  · rintro ⟨⟨x, hx, hy⟩, hs⟩
    exact ⟨⟨x.val, hx ▸ hs⟩, hx, hy⟩

private theorem openFaceUnion_mono {n : ℕ} {S T : Set (Finset (Fin n → F))}
    (h : S ⊆ T) : openFaceUnion S ⊆ openFaceUnion T := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨s, h hs, hx⟩

private theorem openFaceUnion_inter {n : ℕ} {K : FiniteSimplicialComplex F n}
    {S T : Set (Finset (Fin n → F))} (hS : S ⊆ K.faces) (hT : T ⊆ K.faces) :
    openFaceUnion (S ∩ T) = openFaceUnion S ∩ openFaceUnion T := by
  apply Subset.antisymm
    (subset_inter (openFaceUnion_mono inter_subset_left) (openFaceUnion_mono inter_subset_right))
  rintro x ⟨hx, hy⟩
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hy
  let a : Specs.JointGeometry.GEO13_PolyhedralStacks.Face K := ⟨s, hS hs⟩
  let b : Specs.JointGeometry.GEO13_PolyhedralStacks.Face K := ⟨t, hT ht⟩
  have hab := PolyhedralStacks.closedBase_openBase_faceLE (t := a) (s := b) hxs
    (PolyhedralStacks.openBase_subset_closedBase b hxt)
  have hba := PolyhedralStacks.closedBase_openBase_faceLE (t := b) (s := a) hxt
    (PolyhedralStacks.openBase_subset_closedBase a hxs)
  have he : s = t := Finset.Subset.antisymm hab hba
  exact mem_iUnion₂.mpr ⟨s, ⟨hs, he.symm ▸ ht⟩, hxs⟩

open private dOpenFaceUnion from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StackGluing

private theorem preimage_of_face_marking {n m : ℕ} {D : Set (Fin n → F)}
    {A Y : Set (Fin m → F)} (h : CoordinateHomeomorph D A)
    {S : Set (Finset (Fin n → F))}
    (hSY : (fun x : D => (h x).val) '' (Subtype.val ⁻¹' openFaceUnion S) = Y) :
    ∀ x : D, x.val ∈ openFaceUnion S ↔ (h x).val ∈ Y := by
  intro x
  rw [← hSY]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ =>
    (h.injective (Subtype.ext he)) ▸ hy⟩

private theorem triangulate_with_compactification
    (hc : closedTriangulationStatement.{u,v,w}) :
    definableTriangulationStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho n k A B hdA hdB
  let J := compactify '' A
  let C : Fin (k + 1) → Set (Fin n → F) :=
    Fin.cons J (fun i => compactify '' B i)
  have hdJ : Definable E J := compactify_image_definable hdA
  have hCJ : ∀ i, C i ⊆ J := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact subset_rfl
    · exact image_mono (hdB j).2
  have hC : ∀ i, Definable E (C i) ∧ C i ⊆ closure J := by
    intro i
    refine ⟨?_, (hCJ i).trans subset_closure⟩
    exact Fin.cases hdJ (fun j => compactify_image_definable (hdB j).1) i
  have hb : ∃ b : F, ∀ z ∈ closure J, ∀ j, |z j| ≤ b := by
    refine ⟨1, fun z hz j => ?_⟩
    have h₀ : IsClosed {x : Fin n → F | |x j| ≤ 1} :=
      isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const
    apply closure_minimal _ h₀ hz
    rintro _ ⟨x, hx, rfl⟩
    change |squash (x j)| ≤ 1
    exact abs_le.mpr ⟨by linarith [(squash_mem (x j)).1], (squash_mem (x j)).2.le⟩
  obtain ⟨K, hK, h, hd, hmark⟩ :=
    hc E ho (closure J) C (dClosure hdJ) isClosed_closure hb hC
  obtain ⟨S, hS, hmap⟩ := hmark 0
  have hSD : openFaceUnion S ⊆ K.realization :=
    by
      change _ ⊆ FiniteSimplicialComplex.realization K
      rw [← FiniteSimplicialComplex.openFaceUnion_faces K]
      exact openFaceUnion_mono hS
  let r := restrictChart h hSD (subset_closure (s := J))
    (preimage_of_face_marking h hmap)
  let p := compactification A
  let g := r.trans p.symm
  have hdr : DefinableMap E (fun x : openFaceUnion S => (r x).val) :=
    definable_restrict_graph hSD hd (dOpenFaceUnion (K.finite_faces.subset hS))
  refine ⟨K, S, hK, hS, g,
    definable_composition E hdr
      (definable_inverse_graph p.toEquiv (compactification_definable hdA))
      (fun x => (r x).property), ?_⟩
  intro i
  obtain ⟨T, hT, hTi⟩ := hmark i.succ
  have hchar := preimage_of_face_marking h hTi
  refine ⟨S ∩ T, inter_subset_left, ?_⟩
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxT := (show x.val ∈ openFaceUnion (S ∩ T) from hx)
    rw [openFaceUnion_inter hS hT] at hxT
    have hi : (r x).val ∈ compactify '' B i := (hchar ⟨x.val, hSD x.property⟩).mp hxT.2
    obtain ⟨b, hb, he⟩ := hi
    have he' : p ⟨b, (hdB i).2 hb⟩ = r x := Subtype.ext he
    change (p.symm (r x)).val ∈ B i
    rw [← he', Homeomorph.symm_apply_apply]
    exact hb
  · intro ha
    let x := g.symm ⟨a, (hdB i).2 ha⟩
    have he : g x = ⟨a, (hdB i).2 ha⟩ := g.apply_symm_apply _
    have he' : r x = p ⟨a, (hdB i).2 ha⟩ := by
      simpa [g, Homeomorph.trans_apply] using congrArg p he
    refine ⟨x, ?_, congrArg Subtype.val he⟩
    change x.val ∈ openFaceUnion (S ∩ T)
    rw [openFaceUnion_inter hS hT]
    refine ⟨x.property, (hchar ⟨x.val, hSD x.property⟩).mpr ?_⟩
    change (r x).val ∈ compactify '' B i
    rw [he']
    exact mem_image_of_mem _ ha


open Specs.JointGeometry.GEO13_PolyhedralStacks
open Specs.JointGeometry.GEO13_StackGluing
open JointGeometry.GEO13.PolyhedralStacks

local notation "StackCell" => Specs.JointGeometry.GEO13_PolyhedralStacks.Cell

open private finite_cells from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolyhedralStacks

open private openSimplex_nonempty from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaceLimits
open private exists_model_point targetOpenCell_mem_closedCell_iff targetClosedCell_cover
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StackGluing

private def subcomplexOfClosedUnion {n : ℕ} (K : FiniteSimplicialComplex F n)
    (S : Set (Finset (Fin n → F))) (hS : S ⊆ K.faces)
    (hdown : ∀ s ∈ S, ∀ t : Finset (Fin n → F), t ⊆ s → t.Nonempty → t ∈ S) :
    FiniteSimplicialComplex F n where
  toSimplicialComplex :=
    { faces := S
      isRelLowerSet_faces := fun s hs =>
        ⟨K.toSimplicialComplex.nonempty_of_mem_faces (hS hs), fun t ht hne => hdown s hs t ht hne⟩
      indep := fun hs => K.toSimplicialComplex.indep (hS hs)
      inter_subset_convexHull := fun hs ht =>
        K.toSimplicialComplex.inter_subset_convexHull (hS hs) (hS ht) }
  finite_faces := K.finite_faces.subset hS

private theorem closedFaceUnion_downward (ho : IsOMinimal E) {n : ℕ}
    {K : FiniteSimplicialComplex F n} {S : Set (Finset (Fin n → F))}
    (hS : S ⊆ K.faces) (hc : IsClosed (openFaceUnion S)) :
    ∀ s ∈ S, ∀ t : Finset (Fin n → F), t ⊆ s → t.Nonempty → t ∈ S := by
  intro s hs t hts hte
  have ht := K.toSimplicialComplex.down_closed (hS hs) hts hte
  obtain ⟨x, hx⟩ := openSimplex_nonempty hte
  have hx' : x ∈ openFaceUnion S := by
    apply closure_minimal (s := openSimplex s) (fun y hy => mem_iUnion₂.mpr ⟨s, hs, hy⟩) hc
    rw [closure_open_simplex E ho]
    exact convexHull_mono (Finset.coe_subset.mpr hts)
      (openBase_subset_closedBase (⟨t, ht⟩ : Face K) hx)
  obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx'
  let a : Face K := ⟨t, ht⟩
  let b : Face K := ⟨r, hS hr⟩
  have hab := closedBase_openBase_faceLE (t := a) (s := b) hx
    (openBase_subset_closedBase b hxr)
  have hba := closedBase_openBase_faceLE (t := b) (s := a) hxr
    (openBase_subset_closedBase a hx)
  exact (show t = r from Finset.Subset.antisymm hab hba).symm ▸ hr


open private lastHomeomorph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry

private theorem targetCellClosure {n : ℕ} {K : FiniteSimplicialComplex F n}
    {R : FaceRanks K}
    {f g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F}
    (hfg : ∀ s i, EqOn (g s i) (f s i) (openBase s))
    (hgraph : ∀ s i, closure ((fun x => (x, f s i x)) '' openBase s) =
      (fun x => (x, g s i x)) '' closedBase s)
    (hband : ∀ s (i j : Fin (R.count s)), i < j →
      closure {p : (Fin n → F) × F | p.1 ∈ openBase s ∧ f s i p.1 < p.2 ∧ p.2 < f s j p.1} =
        {p | p.1 ∈ closedBase s ∧ g s i p.1 ≤ p.2 ∧ p.2 ≤ g s j p.1})
    (c : StackCell R) : closure (targetOpenCell g c) = targetClosedCell g c := by
  classical
  let e := lastHomeomorph (F := F) n
  by_cases he : c.lower = c.upper
  · have h₁ : targetOpenCell g c = e ⁻¹' ((fun x => (x, f c.face c.lower x)) '' openBase c.face) := by
      ext p
      change (_ ∧ (if c.lower = c.upper then _ else _)) ↔
        (Fin.init p, p (Fin.last n)) ∈ ((fun x => (x, f c.face c.lower x)) '' openBase c.face)
      simp only [he, ite_true, mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨hp, h⟩ => ⟨Fin.init p, hp, rfl, (h.trans (hfg _ _ hp)).symm⟩,
        fun ⟨x, hx, h₁, h₂⟩ => ⟨h₁ ▸ hx, h₁ ▸ (h₂.symm.trans (hfg _ _ hx).symm)⟩⟩
    rw [h₁, ← e.preimage_closure, hgraph]
    ext p
    change (Fin.init p, p (Fin.last n)) ∈ ((fun x => (x, g c.face c.lower x)) '' closedBase c.face) ↔
      Fin.init p ∈ closedBase c.face ∧ g c.face c.lower (Fin.init p) ≤ p (Fin.last n) ∧
      p (Fin.last n) ≤ g c.face c.upper (Fin.init p)
    simp only [he, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨x, hx, rfl, h⟩
      exact ⟨hx, h.le, h.ge⟩
    · rintro ⟨hp, h₁, h₂⟩
      exact ⟨Fin.init p, hp, rfl, h₁.antisymm h₂⟩
  · have hlt : c.lower < c.upper := by
      have h := c.adjacent
      omega
    have h₁ : targetOpenCell g c = e ⁻¹'
        {p | p.1 ∈ openBase c.face ∧ f c.face c.lower p.1 < p.2 ∧ p.2 < f c.face c.upper p.1} := by
      ext p
      change (_ ∧ (if c.lower = c.upper then _ else _)) ↔
        Fin.init p ∈ openBase c.face ∧ _
      simp only [he, ite_false]
      exact ⟨fun ⟨hp, h₁, h₂⟩ => ⟨hp, hfg _ _ hp ▸ h₁, hfg _ _ hp ▸ h₂⟩,
        fun ⟨hp, h₁, h₂⟩ => ⟨hp, (hfg _ _ hp).symm ▸ h₁, (hfg _ _ hp).symm ▸ h₂⟩⟩
    rw [h₁, ← e.preimage_closure, hband _ _ _ hlt]
    rfl


private theorem triangulate_zero {k : ℕ} (A : Set (Fin 0 → F)) (B : Fin k → Set (Fin 0 → F))
    (hA : Definable E A) (hB : ∀ i, B i ⊆ A) :
    ∃ K : FiniteSimplicialComplex F 0, CompatibleTriangulation E K A B := by
  classical
  let p : Fin 0 → F := 0
  let s : Finset (Fin 0 → F) := {p}
  let D : Set (Finset (Fin 0 → F)) := {t | t = s ∧ p ∈ A}
  let K : FiniteSimplicialComplex F 0 :=
    { toSimplicialComplex :=
        { faces := D
          isRelLowerSet_faces := by
            intro t ht
            obtain ⟨rfl, hp⟩ := ht
            refine ⟨Finset.singleton_nonempty _, fun r hrs hre => ⟨?_, hp⟩⟩
            obtain ⟨x, hx⟩ := hre
            have he : x = p := Finset.mem_singleton.mp (hrs hx)
            exact Finset.Subset.antisymm hrs (Finset.singleton_subset_iff.mpr (he ▸ hx))
          indep := by
            intro t ht
            obtain ⟨rfl, _⟩ := ht
            exact affineIndependent_of_subsingleton F _
          inter_subset_convexHull := by
            intro t r ht hr
            obtain ⟨rfl, _⟩ := ht
            obtain ⟨rfl, _⟩ := hr
            simp only [Set.inter_self, subset_rfl] }
      finite_faces := (finite_singleton s).subset (fun t ht => ht.1) }
  have hK : K.HasRationalVertices := fun _ _ j => Fin.elim0 j
  have hs : Specs.JointGeometry.GEO13_Complexes.openSimplex s = {p} := by
    ext x
    have he : x = p := Subsingleton.elim _ _
    subst x
    exact ⟨fun _ => rfl, fun _ => ⟨fun _ => 1, by simp [s], by simp [s], by simp [s]⟩⟩
  have he : Specs.JointGeometry.GEO13_Complexes.FiniteSimplicialComplex.realization K = A := by
    change FiniteSimplicialComplex.realization K = A
    rw [← FiniteSimplicialComplex.openFaceUnion_faces K]
    ext x
    have hx : x = p := Subsingleton.elim _ _
    subst x
    constructor
    · intro h
      obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp h
      exact (show t = s ∧ p ∈ A from ht).2
    · intro h
      exact mem_iUnion₂.mpr ⟨s, ⟨rfl, h⟩, hs.symm ▸ mem_singleton p⟩
  refine ⟨K, hK, Homeomorph.setCongr he, ?_, ?_⟩
  · change DefinableMap E (fun x : Specs.JointGeometry.GEO13_Complexes.FiniteSimplicialComplex.realization K => x.val)
    exact definable_restrict_map (he.symm ▸ hA) (fun j => scalar_coord j)
  · intro i
    refine ⟨{t ∈ D | p ∈ B i}, fun t ht => ht.1, ?_⟩
    ext x
    have hx : x = p := Subsingleton.elim _ _
    subst x
    constructor
    · rintro ⟨x, hx, he'⟩
      obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp hx
      exact (show t ∈ D ∧ p ∈ B i from ht).2
    · intro hp
      have hpA := hB i hp
      refine ⟨⟨p, he.symm ▸ hpA⟩, ?_, rfl⟩
      exact mem_iUnion₂.mpr ⟨s, ⟨⟨rfl, hpA⟩, hp⟩, hs.symm ▸ mem_singleton p⟩

private theorem triangulate_target (ho : IsOMinimal E) {n k : ℕ}
    {K : FiniteSimplicialComplex F n} (hK : K.HasRationalVertices)
    {R : FaceRanks K}
    (g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F)
    (hcont : ∀ s i, ContinuousOn (g s i) (closedBase s))
    (hdef : ∀ s i, DefinableMap E (fun x : closedBase s => fun _ : Fin 1 => g s i x))
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (hts : FaceLE t s) i, EqOn (g s i)
      (g t (R.restrict hts i)) (closedBase t))
    (hcl : ∀ c : StackCell R, closure (targetOpenCell g c) = targetClosedCell g c)
    {A : Set (Fin (n + 1) → F)} {B : Fin k → Set (Fin (n + 1) → F)}
    (hA : IsClosed A) (hB : ∀ i, B i ⊆ A)
    (hcover : ∀ p ∈ A, ∃ c : StackCell R, p ∈ targetOpenCell g c)
    (hcompatA : ∀ (c : StackCell R) p, p ∈ targetOpenCell g c → p ∈ A → targetOpenCell g c ⊆ A)
    (hcompatB : ∀ i (c : StackCell R) p, p ∈ targetOpenCell g c → p ∈ B i →
      targetOpenCell g c ⊆ B i) :
    ∃ L : FiniteSimplicialComplex F (n + 1), CompatibleTriangulation E L A B := by
  classical
  obtain ⟨M⟩ := buildSectionModel hK R
  let C : Set (StackCell R) := {c | targetOpenCell g c ⊆ A}
  have hclosed : ∀ c ∈ C, targetClosedCell g c ⊆ A := by
    intro c hc
    rw [← hcl]
    exact closure_minimal hc hA
  have hsel : ∀ c ∈ C, ∀ d, openCell M d ⊆ cellBoundary M c → d ∈ C := by
    intro c hc d hd p hp
    apply hclosed c hc
    obtain ⟨q, hq, he⟩ := exists_model_point M d hp.1
    have hq' : q ∈ closedCell M c := (hd hq).1
    have hh := (openCell_mem_closedCell_iff M hq (c := c)).mp hq'
    exact (targetOpenCell_mem_closedCell_iff M hstrict @hagrees hp).mpr hh
  have htarget : (⋃ c ∈ C, targetClosedCell g c) = A := by
    ext p
    constructor
    · intro hp
      obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.mp hp
      exact hclosed c hc hpc
    · intro hp
      obtain ⟨c, hpc⟩ := hcover p hp
      refine mem_iUnion₂.mpr ⟨c, hcompatA c p hpc hp, ?_⟩
      rw [← hcl]
      exact subset_closure hpc
  obtain ⟨L, hL, S, hSL, h, hS, hd, _, hmarks⟩ :=
    stack_gluing E ho hK M g hcont hdef hstrict @hagrees C hsel
  have hSC : IsClosed (openFaceUnion S) := by
    change IsClosed (Specs.JointGeometry.GEO13_Complexes.openFaceUnion S)
    rw [hS]
    haveI := finite_cells R
    exact (toFinite C).isClosed_biUnion (fun c _ => isClosed_closedCell M c)
  let L' := subcomplexOfClosedUnion L S hSL (closedFaceUnion_downward ho hSL hSC)
  have he : Specs.JointGeometry.GEO13_Complexes.FiniteSimplicialComplex.realization L' = Specs.JointGeometry.GEO13_Complexes.openFaceUnion S :=
    (FiniteSimplicialComplex.openFaceUnion_faces L').symm
  let t : CoordinateHomeomorph L'.realization A :=
    (Homeomorph.setCongr he).trans (h.trans (Homeomorph.setCongr htarget))
  refine ⟨L', fun x hx => hL x (hSL hx), t, ?_, ?_⟩
  · apply dCongr hd
    intro z
    change (∃ x : Specs.JointGeometry.GEO13_Complexes.FiniteSimplicialComplex.realization L',
      z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = (t x).val) ↔
      ∃ x : Specs.JointGeometry.GEO13_Complexes.openFaceUnion S, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = (h x).val
    exact ⟨fun ⟨x, hx, hy⟩ => ⟨⟨x.val, he ▸ x.property⟩, hx, hy⟩,
      fun ⟨x, hx, hy⟩ => ⟨⟨x.val, he.symm ▸ x.property⟩, hx, hy⟩⟩
  · choose T hTS _ hT using fun c : C => hmarks c.val c.property
    intro i
    let Q := {c : C | targetOpenCell g c.val ⊆ B i}
    refine ⟨⋃ c ∈ Q, T c, ?_, ?_⟩
    · intro s hs
      obtain ⟨c, _, hcs⟩ := mem_iUnion₂.mp hs
      exact hTS c hcs
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
        obtain ⟨c, hc, hcs⟩ := mem_iUnion₂.mp hs
        apply hc
        rw [← hT c]
        exact ⟨⟨x.val, he ▸ x.property⟩, mem_iUnion₂.mpr ⟨s, hcs, hxs⟩, rfl⟩
      · intro hy
        obtain ⟨c, hcy⟩ := hcover y (hB i hy)
        let a : C := ⟨c, hcompatA c y hcy (hB i hy)⟩
        have ha : a ∈ Q := hcompatB i c y hcy hy
        rw [← hT a] at hcy
        obtain ⟨x, hx, hxy⟩ := hcy
        obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
        exact ⟨⟨x.val, he.symm ▸ x.property⟩,
          mem_iUnion₂.mpr ⟨s, mem_iUnion₂.mpr ⟨a, ha, hs⟩, hxs⟩, hxy⟩


open private continuous_init continuous_snoc scalar_totalCut totalCut
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private dCoordEq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StackGluing
open private definable_chart_preimage definable_cell_carrier from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep
open private closed_hull from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaceLimits
open private compatible_cell_subset from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellStep

private def liftBaseChart {n : ℕ} {S T : Set (Fin n → F)} (h : CoordinateHomeomorph S T) :
    CoordinateHomeomorph (Fin.init ⁻¹' S) (Fin.init ⁻¹' T) where
  toFun x := ⟨Fin.snoc (h ⟨Fin.init x.val, x.property⟩).val (x.val (Fin.last n)),
    by simpa only [mem_preimage, Fin.init_snoc] using (h ⟨Fin.init x.val, x.property⟩).property⟩
  invFun y := ⟨Fin.snoc (h.symm ⟨Fin.init y.val, y.property⟩).val (y.val (Fin.last n)),
    by simpa only [mem_preimage, Fin.init_snoc] using (h.symm ⟨Fin.init y.val, y.property⟩).property⟩
  left_inv x := by
    apply Subtype.ext
    simp only [Fin.init_snoc, Fin.snoc_last]
    change Fin.snoc (h.symm (h ⟨Fin.init x.val, x.property⟩)).val (x.val (Fin.last n)) = x.val
    rw [h.symm_apply_apply, Fin.snoc_init_self]
  right_inv y := by
    apply Subtype.ext
    simp only [Fin.init_snoc, Fin.snoc_last]
    change Fin.snoc (h (h.symm ⟨Fin.init y.val, y.property⟩)).val (y.val (Fin.last n)) = y.val
    rw [h.apply_symm_apply, Fin.snoc_init_self]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_snoc
      (h.continuous.comp ((continuous_init.comp continuous_subtype_val).subtype_mk _)).subtype_val
      ((continuous_apply _).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_snoc
      (h.symm.continuous.comp ((continuous_init.comp continuous_subtype_val).subtype_mk _)).subtype_val
      ((continuous_apply _).comp continuous_subtype_val)

private theorem liftBaseChart_definable {n : ℕ} {S T : Set (Fin n → F)}
    {h : CoordinateHomeomorph S T} (hd : DefinableMap E (fun x : S => (h x).val)) :
    DefinableMap E (fun x : Fin.init ⁻¹' S => (liftBaseChart h x).val) := by
  have h₀ := dPull hd (Sum.map Fin.castSucc Fin.castSucc)
  have h₁ := dCoordEq (E := E) (.inl (Fin.last n) : Fin (n + 1) ⊕ Fin (n + 1)) (.inr (Fin.last n))
  apply dCongr (dAnd h₀ h₁)
  intro z
  change (∃ x : Fin.init ⁻¹' S, z ∘ Sum.inl = x.val ∧
    z ∘ Sum.inr = (liftBaseChart h x).val) ↔
    (∃ x : S, Fin.init (z ∘ Sum.inl) = x.val ∧ Fin.init (z ∘ Sum.inr) = (h x).val) ∧
    z (.inl (Fin.last n)) = z (.inr (Fin.last n))
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨⟨⟨Fin.init x.val, x.property⟩, congrArg Fin.init hx, ?_⟩, ?_⟩
    · simpa [liftBaseChart] using congrArg Fin.init hy
    · exact (congrFun hx (Fin.last n)).trans (by simpa [liftBaseChart] using
        (congrFun hy (Fin.last n)).symm)
  · rintro ⟨⟨x, hx, hy⟩, hlast⟩
    have hz : Fin.init (z ∘ Sum.inl) ∈ S := hx.symm ▸ x.property
    refine ⟨⟨z ∘ Sum.inl, hz⟩, rfl, ?_⟩
    have he : (⟨_, hz⟩ : S) = x := Subtype.ext hx
    change z ∘ Sum.inr = Fin.snoc (h ⟨_, hz⟩).val (z (.inl (Fin.last n)))
    rw [he, ← hy, hlast]
    exact (Fin.snoc_init_self _).symm

private theorem liftBaseChart_preimage_definable {n : ℕ} {S T : Set (Fin n → F)}
    {h : CoordinateHomeomorph S T} (hd : DefinableMap E (fun x : S => (h x).val))
    {A : Set (Fin (n + 1) → F)} (hA : Definable E A) :
    Definable E {x : Fin (n + 1) → F | ∃ hx : Fin.init x ∈ S, (liftBaseChart h ⟨x, hx⟩).val ∈ A} := by
  apply dCongr (definable_chart_preimage (liftBaseChart_definable hd) hA)
  intro x
  exact ⟨fun ⟨hx, h⟩ => ⟨⟨x, hx⟩, rfl, h⟩, fun ⟨y, hy, hy'⟩ => hy ▸ ⟨y.property, hy'⟩⟩

private theorem liftBaseChart_preimage_closed {n : ℕ} {S T : Set (Fin n → F)}
    {h : CoordinateHomeomorph S T} (hS : IsClosed S)
    {A : Set (Fin (n + 1) → F)} (hA : IsClosed A) :
    IsClosed {x : Fin (n + 1) → F | ∃ hx : Fin.init x ∈ S, (liftBaseChart h ⟨x, hx⟩).val ∈ A} := by
  let j := liftBaseChart h
  have hc : IsClosed ((Fin.init : (Fin (n + 1) → F) → Fin n → F) ⁻¹' S) := hS.preimage continuous_init
  have hh : IsClosed ((fun x => (j x).val) ⁻¹' A) :=
    hA.preimage (continuous_subtype_val.comp j.continuous)
  convert hc.isClosedEmbedding_subtypeVal.isClosedMap _ hh using 1
  ext x
  exact ⟨fun ⟨hx, hh⟩ => ⟨⟨x, hx⟩, hh, rfl⟩, fun ⟨y, hy, he⟩ => he ▸ ⟨y.property, hy⟩⟩

private theorem realization_closed (ho : IsOMinimal E) {n : ℕ}
    (K : FiniteSimplicialComplex F n) : IsClosed (FiniteSimplicialComplex.realization K) :=
  K.finite_faces.isClosed_biUnion (fun s _ => closed_hull ho s)

private theorem realization_bounded {n : ℕ} (K : FiniteSimplicialComplex F n) :
    ∃ b : F, 0 ≤ b ∧ ∀ x ∈ K.realization, ∀ i, |x i| ≤ b := by
  classical
  have hv : K.toSimplicialComplex.vertices.Finite := by
    rw [Geometry.SimplicialComplex.vertices_eq]
    exact K.finite_faces.biUnion (fun s _ => s.finite_toSet)
  let U := hv.toFinset
  let b : F := ∑ v ∈ U, ∑ i : Fin n, |v i|
  have hb (v) (hv : v ∈ K.toSimplicialComplex.vertices) (i : Fin n) : |v i| ≤ b :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun j _ => abs_nonneg (w j))
        (show v ∈ U by simpa [U] using hv))
  refine ⟨b, Finset.sum_nonneg (fun v _ => Finset.sum_nonneg fun j _ => abs_nonneg (v j)), ?_⟩
  intro x hx i
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  apply abs_le.mpr
  apply (convexHull_min (s := (s : Set (Fin n → F))) (t := {x | x i ∈ Icc (-b) b}) ?_ ?_) hx
  · intro v hv
    have hvertex : v ∈ K.toSimplicialComplex.vertices := by
      rw [Geometry.SimplicialComplex.vertices_eq]
      exact mem_iUnion₂.mpr ⟨s, hs, hv⟩
    exact abs_le.mp (hb v hvertex i)
  · exact (convex_Icc (𝕜 := F) (-b) b).linear_preimage
      (LinearMap.proj i : (Fin n → F) →ₗ[F] F)


private theorem triangulation_transport {n m k : ℕ} {L : FiniteSimplicialComplex F m}
    {A A' : Set (Fin n → F)} {B B' : Fin k → Set (Fin n → F)}
    (e : CoordinateHomeomorph A' A) (he : DefinableMap E (fun x : A' => (e x).val))
    (hB : ∀ i, B i ⊆ A) (hm : ∀ (i : Fin k) (x : A'), x.val ∈ B' i ↔ (e x).val ∈ B i)
    (h : CompatibleTriangulation E L A' B') : CompatibleTriangulation E L A B := by
  obtain ⟨hL, g, hg, hmark⟩ := h
  refine ⟨hL, g.trans e, definable_composition E hg he (fun x => (g x).property), ?_⟩
  intro i
  obtain ⟨S, hSL, hS⟩ := hmark i
  refine ⟨S, hSL, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    apply (hm i (g x)).mp
    rw [← hS]
    exact ⟨x, hx, rfl⟩
  · intro hy
    let p := e.symm ⟨y, hB i hy⟩
    have hp : p.val ∈ B' i := (hm i p).mpr (by simpa [p] using hy)
    rw [← hS] at hp
    obtain ⟨x, hx, heq⟩ := hp
    refine ⟨x, hx, ?_⟩
    change (e (g x)).val = y
    rw [show g x = p from Subtype.ext heq]
    simp [p]

open private dOpenSimplex from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StackGluing

open private rank_interval_cover from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolyhedralStacks

private theorem membership_stackCell_of_neighbors {n : ℕ} {D : Cell F n}
    (s : Stack D) {z : Fin (n + 1) → F} (hz : Fin.init z ∈ D.carrier)
    {l u : Fin s.count} (ha : u.val = l.val ∨ u.val = l.val + 1)
    (hh : if l = u then z (Fin.last n) = s.cut l ⟨Fin.init z, hz⟩
      else s.cut l ⟨Fin.init z, hz⟩ < z (Fin.last n) ∧ z (Fin.last n) < s.cut u ⟨Fin.init z, hz⟩) :
    z ∈ (stackCell s (if l = u then Sum.inl l else Sum.inr ⟨u.val, u.isLt.trans (Nat.lt_succ_self _)⟩)).carrier := by
  classical
  split_ifs at hh ⊢ with e
  · exact ⟨hz, hh⟩
  · refine ⟨hz, ?_, ?_⟩
    · intro i hi
      have hil : i ≤ l := by
        have hn : l.val ≠ u.val := fun h => e (Fin.ext h)
        change i.val ≤ l.val
        change i.val < u.val at hi
        omega
      exact ((s.strictMono_cut ⟨_, hz⟩).monotone hil).trans_lt hh.1
    · intro i hi
      exact hh.2.trans_le ((s.strictMono_cut ⟨_, hz⟩).monotone (show u ≤ i from hi))

set_option maxHeartbeats 400000 in
private theorem triangulate_lifted (ho : IsOMinimal E) {n k : ℕ}
    {A H : Set (Fin (n + 1) → F)} {B : Fin k → Set (Fin (n + 1) → F)}
    (hdA : Definable E A) (hcA : IsClosed A) (hdH : Definable E H) (hcH : IsClosed H)
    (hbH : ∃ b : F, ∀ z ∈ H, ∀ i, |z i| ≤ b)
    (hfH : ∀ x, {t : F | Fin.snoc x t ∈ H}.Finite)
    (hends : ∀ z ∈ A, ∃ a b : F, Fin.snoc (Fin.init z) a ∈ H ∧
      Fin.snoc (Fin.init z) b ∈ H ∧ a ≤ z (Fin.last n) ∧ z (Fin.last n) ≤ b)
    (hB : ∀ i, B i ⊆ A)
    (d : CylindricalDecomposition F n) (s : ∀ c : d.1, Stack c.val)
    (hd : IsDefinableDecomposition E (⟨liftCells d.1 s, .succ d.2 s⟩ :
      CylindricalDecomposition F (n + 1)))
    (henum : ∀ (c : d.1) (x : c.val.carrier) (t : F),
      Fin.snoc x.val t ∈ H ↔ ∃ i : Fin (s c).count, t = (s c).cut i x)
    (hcompat : Compatible (⟨liftCells d.1 s, .succ d.2 s⟩ :
      CylindricalDecomposition F (n + 1)) (insert A (range B)))
    {K : FiniteSimplicialComplex F n} (hK : K.HasRationalVertices)
    (j : CoordinateHomeomorph K.realization (Fin.init '' A))
    (hdj : DefinableMap E (fun x => (j x).val))
    (parent : Face K → d.1)
    (hparent : ∀ (a : Face K) (x : K.realization), x.val ∈ openBase a →
      (j x).val ∈ (parent a).val.carrier) :
    ∃ L : FiniteSimplicialComplex F (n + 1), CompatibleTriangulation E L A B := by
  classical
  let D := FiniteSimplicialComplex.realization K
  let e := liftBaseChart j
  let pull (Q : Set (Fin (n + 1) → F)) : Set (Fin (n + 1) → F) :=
    {z | ∃ hz : Fin.init z ∈ D, (e ⟨z, hz⟩).val ∈ Q}
  let H₀ : Set ((Fin n → F) × F) := (lastHomeomorph n).symm ⁻¹' pull H
  have hcD := realization_closed ho K
  have hcH₀ : IsClosed H₀ :=
    (liftBaseChart_preimage_closed hcD hcH).preimage (lastHomeomorph n).symm.continuous
  have hdH₀ : Definable E {z : Fin n ⊕ Fin 1 → F | (z ∘ Sum.inl, z (Sum.inr 0)) ∈ H₀} := by
    apply dCongr (dPull (liftBaseChart_preimage_definable hdj hdH)
      (Fin.lastCases (.inr 0) Sum.inl : Fin (n + 1) → Fin n ⊕ Fin 1))
    intro z
    have he : Fin.snoc (z ∘ Sum.inl) (z (Sum.inr 0)) =
        z ∘ Fin.lastCases (.inr 0) Sum.inl := by
      funext i
      exact Fin.lastCases (by simp) (fun j => by simp) i
    change Fin.snoc (z ∘ Sum.inl) (z (Sum.inr 0)) ∈ pull H ↔ _ ∈ pull H
    rw [he]
  have hfH₀ (x : Fin n → F) : {t | (x, t) ∈ H₀}.Finite := by
    by_cases hx : x ∈ D
    · apply (hfH (j ⟨x, hx⟩).val).subset
      rintro t ⟨ht, hm⟩
      simpa [e, liftBaseChart, lastHomeomorph] using hm
    · apply (finite_empty : (∅ : Set F).Finite).subset
      rintro t ⟨ht, hm⟩
      exact (hx (by simpa [lastHomeomorph] using ht)).elim
  obtain ⟨b, hb, hD⟩ := realization_bounded K
  obtain ⟨c, hc⟩ := hbH
  have hbH₀ : ∃ b : F, ∀ p : (Fin n → F) × F, p ∈ H₀ →
      (∀ i, |p.1 i| ≤ b) ∧ |p.2| ≤ b := by
    refine ⟨max b c, ?_⟩
    rintro ⟨x,t⟩ ⟨hx, h⟩
    exact ⟨fun i => (hD x (by simpa [lastHomeomorph] using hx) i).trans (le_max_left _ _),
      (by simpa [e, liftBaseChart, lastHomeomorph] using (hc _ h (Fin.last n)).trans (le_max_right b c))⟩
  let kcut (a : Face K) := (s (parent a)).count
  let φ (x : Fin n → F) := if hx : x ∈ D then (j ⟨x, hx⟩).val else 0
  let f (a : Face K) (i : Fin (kcut a)) (x : Fin n → F) :=
    totalCut (s (parent a)) i (φ x)
  have hSD (a : Face K) : openBase a ⊆ D :=
    (openBase_subset_closedBase a).trans (K.toSimplicialComplex.convexHull_subset_space a.property)
  have hfx (a : Face K) (x) (hx : x ∈ openBase a) (i) :
      f a i x = (s (parent a)).cut i ⟨(j ⟨x, hSD a hx⟩).val, hparent a _ hx⟩ := by
    simp [f, φ, totalCut, hSD a hx, hparent a ⟨x, hSD a hx⟩ hx]
  have hdsub (a : Face K) : Definable E (openBase a) :=
    dOpenSimplex a.val
  have hdef (a : Face K) (i) : DefinableMap E (fun x : openBase a => fun _ : Fin 1 => f a i x) := by
    have hmap := definable_restrict_graph (hSD a) hdj (hdsub a)
    have ht : DefinableMap E (fun y : (univ : Set (Fin n → F)) =>
        fun _ : Fin 1 => totalCut (s (parent a)) i y.val) :=
      definable_restrict_map (by let _ := E.interpretation; exact Set.definable_univ)
        (fun _ => scalar_totalCut (definable_cell_carrier hd.1 (parent a)) (hd.2 (parent a) i))
    have heq : (fun x : openBase a => fun _ : Fin 1 => f a i x) =
        (fun x : openBase a => fun _ : Fin 1 => totalCut (s (parent a)) i (j ⟨x.val, hSD a x.property⟩).val) := by
      funext x l
      simp [f, φ, hSD a x.property]
    rw [heq]
    exact definable_composition E hmap ht (fun _ => mem_univ _)
  have hcont (a : Face K) (i) : ContinuousOn (f a i) (openBase a) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : openBase a =>
        (s (parent a)).cut i ⟨(j ⟨x.val, hSD a x.property⟩).val, hparent a _ x.property⟩) :=
      ((s (parent a)).continuous_cut i).comp
        ((j.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_val.subtype_mk _)
    exact hc.congr (fun x => (hfx a x.val x.property i).symm)
  have hstrict (a : Face K) (x) (hx : x ∈ openBase a) : StrictMono (fun i => f a i x) := by
    intro i j hij
    simpa only [hfx a x hx] using (s (parent a)).strictMono_cut ⟨_, hparent a _ hx⟩ hij
  have hmemH (a : Face K) (x) (hx : x ∈ openBase a) (t : F) :
      (x,t) ∈ H₀ ↔ ∃ i, f a i x = t := by
    have hh := henum (parent a) ⟨(j ⟨x, hSD a hx⟩).val, hparent a _ hx⟩ t
    have he : (x,t) ∈ H₀ ↔ Fin.snoc (j ⟨x, hSD a hx⟩).val t ∈ H := by
      change Fin.snoc x t ∈ pull H ↔ _
      constructor
      · rintro ⟨hz, hzH⟩
        simpa [e, liftBaseChart] using hzH
      · intro hz
        refine ⟨by simpa using hSD a hx, ?_⟩
        simpa [e, liftBaseChart] using hz
    rw [he, hh]
    exact exists_congr (fun i => by rw [hfx a x hx]; exact eq_comm)
  obtain ⟨g, rank, hgp, hgr, hrmono, hrid, hrcomp, hband⟩ :=
    face_limits E ho K H₀ kcut f hdH₀ hcH₀ hfH₀ hbH₀ hdef hcont hstrict hmemH
  let R : FaceRanks K := ⟨kcut, (fun {t s} h => rank s t h),
    (fun {t s} h => hrmono s t h), (fun s i => hrid s _ i),
    (fun {r t s} hrt hts i => hrcomp s t r hts hrt i)⟩
  have hgstrict (a : Face K) (x) (hx : x ∈ openBase a) : StrictMono (fun i => g a i x) := by
    intro i j hij
    simpa only [(hgp a i).2.1 hx, (hgp a j).2.1 hx] using hstrict a x hx hij
  have hgcompat {t a : Face K} (h : FaceLE t a) (i : Fin (R.count a)) :
      EqOn (g a i) (g t (R.restrict h i)) (closedBase t) := hgr a t h i
  have hgcl := targetCellClosure (R := R) (fun a i => (hgp a i).2.1)
    (fun a i => (hgp a i).2.2.2) hband
  let A₀ := pull A
  let B₀ := fun i => pull (B i)
  have hcA₀ : IsClosed A₀ := liftBaseChart_preimage_closed hcD hcA
  have hB₀ (i) : B₀ i ⊆ A₀ := by
    rintro z ⟨hz, h⟩
    exact ⟨hz, hB i h⟩
  have hcover : ∀ z ∈ A₀, ∃ a : StackCell R, z ∈ targetOpenCell g a := by
    rintro z ⟨hz, hza⟩
    obtain ⟨u, v, hu, hv, hu₁, hv₁⟩ := hends _ hza
    have hu' : (Fin.init z,u) ∈ H₀ := by
      refine ⟨by simpa [lastHomeomorph] using hz, ?_⟩
      simpa [e, liftBaseChart, lastHomeomorph] using hu
    have hv' : (Fin.init z,v) ∈ H₀ := by
      refine ⟨by simpa [lastHomeomorph] using hz, ?_⟩
      simpa [e, liftBaseChart, lastHomeomorph] using hv
    have hz' : Fin.init z ∈ openFaceUnion K.faces := by
      rw [FiniteSimplicialComplex.openFaceUnion_faces K]
      exact hz
    obtain ⟨a, ha, hza'⟩ := mem_iUnion₂.mp hz'
    let a' : Face K := ⟨a,ha⟩
    obtain ⟨i, hi⟩ := (hmemH a' _ hza' u).mp hu'
    obtain ⟨l, hl⟩ := (hmemH a' _ hza' v).mp hv'
    have hil : i ≤ l := (hstrict a' _ hza').le_iff_le.mp (hi.trans_le ((hu₁.trans hv₁).trans_eq hl.symm))
    obtain ⟨r, t, _, _, hrt, hyt⟩ := rank_interval_cover (f := fun i => f a' i (Fin.init z))
      i l (z (Fin.last n)) hil (hi.trans_le (by simpa [e, liftBaseChart, lastHomeomorph] using hu₁))
      ((by simpa [e, liftBaseChart, lastHomeomorph] using hv₁ : z (Fin.last n) ≤ v).trans_eq hl.symm)
    refine ⟨⟨a',r,t,hrt⟩, hza', ?_⟩
    simpa only [(hgp a' r).2.1 hza', (hgp a' t).2.1 hza'] using hyt
  let lifted : CylindricalDecomposition F (n + 1) := ⟨liftCells d.1 s, .succ d.2 s⟩
  have hcell (a : StackCell R) :
      ∃ b : lifted.1, ∀ z ∈ targetOpenCell g a,
        ∃ hz : Fin.init z ∈ D, (e ⟨z,hz⟩).val ∈ b.val.carrier := by
    let idx : Fin (s (parent a.face)).count ⊕ Fin ((s (parent a.face)).count + 1) :=
      if a.lower = a.upper then Sum.inl a.lower else Sum.inr ⟨a.upper.val, (show a.upper.val < (s (parent a.face)).count from a.upper.isLt).trans (Nat.lt_succ_self _)⟩
    refine ⟨⟨stackCell (s (parent a.face)) idx, ⟨parent a.face, idx, rfl⟩⟩, ?_⟩
    rintro z ⟨hz, h⟩
    refine ⟨hSD a.face hz, ?_⟩
    have hbase : Fin.init (e ⟨z,hSD a.face hz⟩).val ∈ (parent a.face).val.carrier := by
      simpa [e, liftBaseChart] using hparent a.face ⟨_, hSD a.face hz⟩ hz
    apply membership_stackCell_of_neighbors _ hbase a.adjacent
    simpa [e, liftBaseChart, ← hfx a.face _ hz, ← (hgp a.face a.lower).2.1 hz,
      ← (hgp a.face a.upper).2.1 hz] using h
  have hmark (Q : Set (Fin (n + 1) → F)) (hQ : Q ∈ insert A (range B))
      (a : StackCell R) (z) (hz : z ∈ targetOpenCell g a) (hzQ : z ∈ pull Q) :
      targetOpenCell g a ⊆ pull Q := by
    obtain ⟨b, hb⟩ := hcell a
    obtain ⟨_, hzb⟩ := hb z hz
    obtain ⟨_, hzQ⟩ := hzQ
    have hsub := compatible_cell_subset hcompat hQ b hzb hzQ
    intro y hy
    obtain ⟨hyD, hyb⟩ := hb y hy
    exact ⟨hyD, hsub hyb⟩
  obtain ⟨L, hL⟩ := triangulate_target (R := R) ho hK g (fun a i => (hgp a i).1)
    (fun a i => (hgp a i).2.2.1) hgstrict @hgcompat hgcl hcA₀ hB₀ hcover
    (hmark A (mem_insert _ _)) (fun i => hmark (B i) (Or.inr (mem_range_self i)))
  let fchart : CoordinateHomeomorph A₀ A :=
    restrictChart e (fun _ hx => hx.choose) (fun z hz => mem_image_of_mem Fin.init hz)
      (fun x => ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨x.property, hm⟩⟩)
  have hdA₀ : Definable E A₀ := liftBaseChart_preimage_definable hdj hdA
  have hdfchart : DefinableMap E (fun x : A₀ => (fchart x).val) :=
    definable_restrict_graph (fun _ (hx : _ ∈ A₀) => hx.choose) (liftBaseChart_definable hdj) hdA₀
  have hrel (i : Fin k) (x : A₀) : x.val ∈ B₀ i ↔ (fchart x).val ∈ B i := by
    change (∃ hx : Fin.init x.val ∈ D, (e ⟨x.val, hx⟩).val ∈ B i) ↔
      (e ⟨x.val, x.property.choose⟩).val ∈ B i
    exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨x.property.choose, hm⟩⟩
  exact ⟨L, triangulation_transport fchart hdfchart hB hrel hL⟩


open private definable_image_shear definable_shear_graph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Stack

private theorem parent_cell_of_face {n l : ℕ} {K : FiniteSimplicialComplex F n}
    {d : CylindricalDecomposition F n} {U : Set (Fin n → F)}
    (j : CoordinateHomeomorph K.realization U)
    (cells : Fin l → d.1)
    (hcover : ∀ x ∈ U, ∃ i, x ∈ (cells i).val.carrier)
    (hmark : IsCompatibleFaceHomeomorph E j K.faces (fun i => (cells i).val.carrier))
    (a : Face K) :
    ∃ c : d.1, ∀ x : K.realization, x.val ∈ openBase a → (j x).val ∈ c.val.carrier := by
  have ha : openBase a ⊆ K.realization :=
    (openBase_subset_closedBase a).trans (K.toSimplicialComplex.convexHull_subset_space a.property)
  obtain ⟨x, hx⟩ := openSimplex_nonempty (K.toSimplicialComplex.nonempty_of_mem_faces a.property)
  let x₀ : K.realization := ⟨x, ha hx⟩
  obtain ⟨i, hi⟩ := hcover _ (j x₀).property
  obtain ⟨T, hTK, hT⟩ := hmark.2 i
  have hchar := preimage_of_face_marking j hT
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp ((hchar x₀).mpr hi)
  let b' : Face K := ⟨b,hTK hb⟩
  have h₁ := closedBase_openBase_faceLE (t := a) (s := b') hx
    (openBase_subset_closedBase b' hxb)
  have h₂ := closedBase_openBase_faceLE (t := b') (s := a) hxb (openBase_subset_closedBase a hx)
  have he : a.val = b := Finset.Subset.antisymm h₁ h₂
  exact ⟨cells i, fun y hy => (hchar y).mp (mem_iUnion₂.mpr ⟨a.val, he.symm ▸ hb, hy⟩)⟩

set_option maxHeartbeats 400000 in
theorem closed_triangulation : closedTriangulationStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho n
  induction n with
  | zero =>
    intro k A B hdA hcA hbA hB
    exact triangulate_zero A B hdA (fun i => (hB i).2)
  | succ n ih =>
    intro k A B hdA hcA hbA hB
    obtain ⟨closedMarks, hcm, hcdef, hdH, hcH, hHA, hdim, p, h, hdeg, hh, hhi, hdsh,
      hclosedH, hboundedH, hfiniteH, hcA', hbA', hdBase, hcBase, hbBase, hproj, hends,
      d, s, hbase, henum, hd, hcompat, hfront⟩ :=
      compatible_boundary_stacks E ho A hdA hcA hbA (range B) (finite_range B)
        (by rintro _ ⟨i, rfl⟩; exact hB i)
    let A' := h '' A
    let B' := fun i => h '' B i
    let U := Fin.init '' A'
    let H := ⋃ S ∈ insert A closedMarks, frontier S
    let lifted : CylindricalDecomposition F (n + 1) := ⟨liftCells d.1 s, .succ d.2 s⟩
    let C := {c : d.1 | c.val.carrier ⊆ U}
    haveI : Finite d.1 := (decompositionFinite d).to_subtype
    letI : Fintype C := Fintype.ofFinite C
    let a : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
    let cells (i : Fin (Fintype.card C)) : d.1 := (a i).val
    have hcells (x : Fin n → F) (hx : x ∈ U) : ∃ i, x ∈ (cells i).val.carrier := by
      obtain ⟨c, hcx, _⟩ := decompositionPartition d x
      have hsub := compatible_cell_subset hbase (mem_singleton U) c hcx hx
      refine ⟨a.symm ⟨c,hsub⟩, ?_⟩
      simpa [cells] using hcx
    obtain ⟨K, hK, j, hj⟩ := ih U (fun i => (cells i).val.carrier) hdBase hcBase hbBase
      (fun i => ⟨definable_cell_carrier hd.1 (cells i), (a i).property⟩)
    choose parent hparent using parent_cell_of_face j cells hcells hj
    have hcompat' : Compatible lifted (insert A' (range B')) := by
      intro S hS
      apply hcompat S
      rcases hS with rfl | ⟨i,rfl⟩
      · exact ⟨A, mem_insert _ _, rfl⟩
      · exact ⟨B i, Or.inr (Or.inr (mem_range_self i)), rfl⟩
    have hB' : ∀ i, B' i ⊆ A' := fun i => image_mono (hB i).2
    obtain ⟨L, hL⟩ := triangulate_lifted ho (definable_image_shear hhi hdA) hcA' (definable_image_shear hhi hdH)
      hclosedH hboundedH hfiniteH hends hB' d s hd henum hcompat'
      hK j hj.1 parent hparent
    let e := h.image A
    have he : DefinableMap E (fun x : A => (e x).val) := definable_shear_graph hh hdA
    refine ⟨L, triangulation_transport e.symm (definable_inverse_graph e.toEquiv he)
      (fun i => (hB i).2) ?_ hL⟩
    intro i x
    change x.val ∈ h '' B i ↔ (e.symm x).val ∈ B i
    constructor
    · rintro ⟨y, hy, hxy⟩
      have heq : e ⟨y, (hB i).2 hy⟩ = x := Subtype.ext hxy
      simpa [← heq] using hy
    · intro hx
      exact ⟨(e.symm x).val, hx, congrArg Subtype.val (e.apply_symm_apply x)⟩

theorem definable_triangulation : definableTriangulationStatement.{u,v,w} :=
  triangulate_with_compactification closed_triangulation

end

end JointGeometry.GEO13
