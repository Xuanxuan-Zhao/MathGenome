import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_21
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_20
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
namespace JointTopology.Homotopy.Equivariant
open P202.Cellular HCG Set
open Spec (FixedLabels OrbitBoundary OrbitExtension FixedExtension rawFixed)
open private evaluate extendPoint rep_base rep translate_eq rep_eq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_20

private lemma diskLift {Y : Type u} [TopologicalSpace Y] {n : ℕ}
    (f : C(Disk n, Y)) : Continuous (fun z => forgetK.symm (f z)) := by
  let S := CompHaus.of (ULift.{u} (Disk n))
  let g : C(S, Y) := f.comp (⟨ULift.down, Homeomorph.ulift.continuous⟩)
  let ev : (Σ i : (T : CompHaus.{u}) × C(T, Y), i.1) → K Y :=
    fun p => forgetK.symm (p.1.2 p.2)
  have he : Continuous ev := continuous_coinduced_rng
  exact (he.comp (continuous_sigmaMk (i := (⟨S, g⟩ : (T : CompHaus.{u}) × C(T, Y))))).comp
    Homeomorph.ulift.symm.continuous

private lemma cwTopologyEq (Y : Type u) [t : TopologicalSpace Y] [CWStructure Y] :
    TopologicalSpace.compactlyGenerated.{u} Y = t := by
  have : UCompactlyGeneratedSpace.{u} Y := by
    apply uCompactlyGeneratedSpace_of_isClosed
    intro s h
    apply (CWStructure.weak_topology s).mpr
    intro n c
    let S := CompHaus.of (ULift.{u} (Disk n))
    let g : C(S, Y) := (characteristic Y n c).comp ⟨ULift.down, Homeomorph.ulift.continuous⟩
    exact (h S g).preimage Homeomorph.ulift.symm.continuous
  exact eq_compactlyGenerated.symm

theorem orbitExtension : Spec.orbitExtensionType.{u} := by
  intro G _ _ X _ _ _ _ H n b
  let res (f : OrbitExtension b) : C(Disk n, rawFixed X H) :=
    ⟨fun z => evaluate H (X := X)
      ⟨⟨fun q => f.val (q,z), continuous_of_discreteTopology⟩, fun g q => f.property.1 g q z⟩,
      (f.val.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let r : OrbitExtension b → FixedExtension b := fun f =>
    ⟨⟨_, diskLift (res f)⟩, f.property.2 (base H)⟩
  have hf : Continuous (forgetK (X := rawFixed X H)) :=
    continuous_from_compactlyGenerated.{u} (X := rawFixed X H) _ (fun _ g => g.continuous)
  let s : FixedExtension b → OrbitExtension b := fun f =>
    ⟨⟨fun p => (extendPoint H (forgetK (f.val p.2))).val p.1,
      continuous_prod_of_discrete_left.mpr fun q =>
        (continuous_subtype_val.comp (hf.comp f.val.continuous)).const_smul (rep H q)⟩,
      fun g q z => (extendPoint H (forgetK (f.val z))).property g q,
      fun q z => by
        change rep H q • (forgetK (f.val (boundaryInclusion n z))).val = _
        rw [f.property, ← b.property, rep_base]⟩
  refine ⟨⟨r,s,?_,?_⟩,fun _ _ => rfl⟩
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨q,z⟩
    change rep H q • f.val (base H,z) = f.val (q,z)
    rw [← f.property.1, rep_base]
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    apply (forgetK (X := rawFixed X H)).injective
    apply Subtype.ext
    exact (translate_eq H (forgetK (f.val z)) _ 1 (rep_eq H (base H))).trans (one_smul _ _)

theorem fixedCells : Spec.fixedCellsType.{u} := by
  intro G _ _ X _ _ _ _ _ O L
  let F : Set X := {x | ∀ g : G, g ∈ L → g • x = x}
  let B (n : ℕ) : Set (Cell X n) :=
    {c | ∀ g : G, g ∈ L → g • ((O.label n).symm c).2 = ((O.label n).symm c).2}
  have lab (n : ℕ) (p : Σ i, Coset (O.stabilizer n i)) :
      O.label n p ∈ B n ↔ ∀ g : G, g ∈ L → g • p.2 = p.2 := by
    exact Iff.of_eq (congrArg (fun a : Σ i, Coset (O.stabilizer n i) =>
      ∀ g : G, g ∈ L → g • a.2 = a.2) ((O.label n).symm_apply_apply p))
  have disk (n : ℕ) (c : Cell X n) (hc : c ∈ B n) (z : Disk n) :
      characteristic X n c z ∈ F := by
    obtain ⟨⟨i,q⟩,rfl⟩ := (O.label n).surjective c
    intro g hg
    have hq : g • q = q := (lab n _).mp hc g hg
    rw [← O.action, hq]
  have cover : F = ⋃ (n : ℕ) (c : B n), openCell X n c.val := by
    apply Subset.antisymm
    · intro x hx
      have hu : x ∈ ⋃ (n : ℕ) (c : Cell X n), openCell X n c := by
        rw [CWStructure.cover]
        exact mem_univ _
      obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hu
      obtain ⟨⟨i,q⟩,rfl⟩ := (O.label n).surjective c
      refine mem_iUnion₂.mpr ⟨n,⟨_,(lab n ⟨i,q⟩).mpr ?_⟩,hc⟩
      intro g hg
      have hy : x ∈ openCell X n (O.label n ⟨i,g • q⟩) := by
        obtain ⟨z,hz⟩ := hc
        refine ⟨z,?_⟩
        change characteristic X n _ (interiorInclusion n z) = _
        rw [O.action]
        exact (congrArg (g • ·) hz).trans (hx g hg)
      have he : (⟨n,O.label n ⟨i,g • q⟩⟩ : Σ k, Cell X k) = ⟨n,O.label n ⟨i,q⟩⟩ :=
        CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x hy hc
      exact (Sigma.mk.inj ((O.label n).injective (Sigma.mk.inj he).2.eq)).2.eq
    · intro x hx
      obtain ⟨n,c,z,rfl⟩ := mem_iUnion₂.mp hx
      exact disk n c.val c.property (interiorInclusion n z)
  let A : Subcomplex X := ⟨B,by
    intro n c hc
    rw [← cover, P202.Topology.closureOpenCell n c]
    rintro _ ⟨z,rfl⟩
    exact disk n c hc z⟩
  let P (s : Set X) (t : TopologicalSpace s) : Prop :=
    letI := t
    ∃ (_ : CWStructure s) (e : ∀ n, FixedLabels O L n ≃ Cell s n),
      ∀ n p z, (characteristic s n (e n p) z).val = characteristic X n (O.label n p.val) z
  change P F (TopologicalSpace.compactlyGenerated.{u} F)
  have hA : F = A.carrier := cover
  rw [hA]
  obtain ⟨C,e,h⟩ := CWTopology.induced_conditional A
  rw [cwTopologyEq]
  let j (n : ℕ) : FixedLabels O L n ≃ A.cells n :=
    (O.label n).subtypeEquiv fun p => (lab n p).symm
  exact ⟨C,fun n => (j n).trans (e n),fun n p z => h n (j n p) z⟩

end JointTopology.Homotopy.Equivariant
