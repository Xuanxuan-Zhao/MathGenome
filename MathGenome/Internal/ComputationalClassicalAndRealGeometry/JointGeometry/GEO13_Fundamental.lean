import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Homology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Smooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Fundamental
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.SmoothingHomotopies

noncomputable section

namespace JointGeometry.Fundamental

open JointGeometry.Smooth (boundary)
open Specs.JointGeometry.GEO13_Fundamental
open CategoryTheory HomologicalComplex
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.RelativeFundamentalClass
open P202Specs.RelativeSingularChains (inclusion sequence projection)
open JointGeometry.Homology (H HR chains homologyFunctor relativeHomologyFunctor)

universe u

abbrev closedClass := @closedClassValue
abbrev relativeClass := @relativeClassValue
abbrev boundaryClass := @boundaryClassValue

private theorem uniqueAbsoluteClass {n : ℕ} {M : Type u} [TopologicalSpace M]
    [CompactSpace M] (A : Manifold n M) :
    ∃! g : H F₂ (TopCat.of M) (n : ℤ), IsAbsoluteClass n g := by
  obtain ⟨hPoint, o, ho, _⟩ := P202.LocalOrientation.modTwoOrientation n M A
  have hValues (g : H F₂ (TopCat.of M) (n : ℤ)) :
      IsAbsoluteClass n g ↔ HasLocalValues F₂ o Set.univ (absoluteToSupported F₂ M n g) := by
    constructor
    · intro hg x _
      obtain ⟨p, _, hp⟩ := hPoint x
      exact (hp _ (hg x)).trans (hp _ (ho.1 x)).symm
    · intro hg x
      change IsGenerator F₂ (restrictPoint F₂ (Set.mem_univ x) n
        (absoluteToSupported F₂ M n g))
      rw [hg x (Set.mem_univ x)]
      exact ho.1 x
  obtain ⟨g, hg, hu⟩ :=
    (P202.CompactOrientation.ordinaryFundamentalClass F₂ n M A ⟨o, ho⟩ isCompact_univ).2
  exact ⟨g, (hValues g).2 hg, fun g' hg' => hu g' ((hValues g').1 hg')⟩

private theorem epsilon_unique {X : Type*} [Nonempty X] {p : X → Prop}
    (h : ∃! x, p x) : p (Classical.epsilon p) ∧ ∀ x, p x → x = Classical.epsilon p := by
  have he := Classical.epsilon_spec h.exists
  obtain ⟨w, _, hw⟩ := h
  exact ⟨he, fun x hx => (hw x hx).trans (hw _ he).symm⟩

theorem closedClass_spec : Specs.JointGeometry.GEO13_Fundamental.closedClass_spec.{u} := by
  intro n a M _ S hS
  let : CompactSpace M := hS.1
  obtain ⟨E, _⟩ := JointGeometry.Smooth.closedEuclidean S hS
  exact epsilon_unique (uniqueAbsoluteClass (forgetSmooth E))

/-- The canonical smooth collar is a collar of the same boundary pair in P202. -/
private theorem boundaryCollar {n : ℕ} {a : SmoothManifolds.ModelKind}
    {M : Type u} [TopologicalSpace M] (S : SmoothManifolds.AtlasData.SmoothManifold n a M) :
    Nonempty (Collar (boundary S)) := by
  obtain ⟨c⟩ := SmoothManifolds.Collars.collar_exists S
  exact ⟨⟨c.neighborhood, c.isOpen_neighborhood, c.toHomeomorph, c.zero_section⟩⟩

private theorem interiorAtlas {n : ℕ} {a : SmoothManifolds.ModelKind}
    {M : Type u} [TopologicalSpace M] (S : SmoothManifolds.AtlasData.SmoothManifold n a M) :
    Nonempty (Manifold n (Interior (boundary S))) := by
  obtain ⟨E, _⟩ := SmoothManifolds.SmoothingHomotopies.interior_euclidean_structure S
    (SmoothManifolds.isOpen_manifoldInterior S)
  change Nonempty (Manifold n ↥((boundary S)ᶜ))
  rw [SmoothManifolds.compl_intrinsicBoundary]
  exact ⟨forgetSmooth E⟩

/-- Excision identifies the local groups of the interior and the ambient
manifold at points off the boundary. In those groups the generator is unique. -/
private theorem relativeClass_iff_interiorValues {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] (B : Set M) (hB : IsClosed B)
    (A : Manifold n (Interior B)) (o : Orientation F₂ A)
    (g : HR F₂ (boundaryPair M B) (n : ℤ)) :
    IsRelativeClass n B g ↔ HasInteriorValues F₂ B n o.val g := by
  have hPoint := (P202.LocalOrientation.modTwoOrientation n (Interior B) A).1
  let F := relativeHomologyFunctor F₂ (n : ℤ)
  have hLocal (x : Interior B) :
      IsGenerator F₂ (F.map (interiorPointMap B x) g) ↔
        F.map (interiorPointMap B x) g = F.map (interiorLocalInclusion B x) (o.val x) := by
    let := P202.RelativeFundamentalClass.interiorLocalInclusion_isIso F₂ B hB x n
    let e := (asIso (F.map (interiorLocalInclusion B x))).toLinearEquiv
    change IsGenerator F₂ (F.map (interiorPointMap B x) g) ↔
      F.map (interiorPointMap B x) g = e (o.val x)
    obtain ⟨p, _, hp⟩ := hPoint x
    constructor
    · intro hg
      let z := F.map (interiorPointMap B x) g
      have hz : IsGenerator F₂ (e.symm z) :=
        (P202.LocalOrientation.generator_map_iff F₂ e.symm z).2 hg
      have he : e.symm z = o.val x := (hp _ hz).trans (hp _ (o.property.1 x)).symm
      simpa only [e.apply_symm_apply] using congrArg e he
    · intro he
      rw [he]
      exact (P202.LocalOrientation.generator_map_iff F₂ e _).2 (o.property.1 x)
  exact ⟨fun h x => (hLocal x).1 (h x), fun h x => (hLocal x).2 (h x)⟩

theorem relativeClass_spec : Specs.JointGeometry.GEO13_Fundamental.relativeClass_spec.{u} := by
  intro n a M _ _ S
  let : T2Space M := S.topologicalManifold.hausdorff
  have hB := SmoothManifolds.isClosed_intrinsicBoundary S
  obtain ⟨c⟩ := boundaryCollar S
  obtain ⟨A⟩ := interiorAtlas S
  obtain ⟨_, o, ho, _⟩ := P202.LocalOrientation.modTwoOrientation n _ A
  let orient : Orientation F₂ A := ⟨o, ho⟩
  obtain ⟨g, hg, hu⟩ :=
    (P202.RelativeFundamentalClass.interiorClass F₂ n M (boundary S) hB c A orient
      isCompact_univ).1
  apply epsilon_unique
  have hValues := relativeClass_iff_interiorValues (boundary S) hB A orient
  exact ⟨g, (hValues g).2 hg, fun b hb => hu b ((hValues b).1 hb)⟩

theorem boundaryClass_spec : Specs.JointGeometry.GEO13_Fundamental.boundaryClass_spec.{u} := by
  intro q a M _ _ S
  let : CompactSpace (boundary S) := JointGeometry.Smooth.boundaryCompact S
  obtain ⟨AB, _⟩ := JointGeometry.Smooth.boundaryAtlasExists S
  exact epsilon_unique (uniqueAbsoluteClass (forgetSmooth AB))

theorem boundaryClass_eq : Specs.JointGeometry.GEO13_Fundamental.boundaryClass_eq.{u} := by
  intro q a M _ _ S
  let : T2Space M := S.topologicalManifold.hausdorff
  have hB := SmoothManifolds.isClosed_intrinsicBoundary S
  obtain ⟨c⟩ := boundaryCollar S
  obtain ⟨A⟩ := interiorAtlas S
  obtain ⟨AB, _⟩ := JointGeometry.Smooth.boundaryAtlasExists S
  obtain ⟨_, o, ho, _⟩ := P202.LocalOrientation.modTwoOrientation (q + 1) _ A
  let orient : Orientation F₂ A := ⟨o, ho⟩
  have hg := (relativeClass_iff_interiorValues (boundary S) hB A orient
    (relativeClass S)).1 (relativeClass_spec S).1
  apply (boundaryClass_spec S).2
  exact (P202.RelativeFundamentalClass.BoundaryGenerator.connectingLocalValues_isOrientation
    F₂ c hB q A orient (forgetSmooth AB) (pairExact (boundary S)) (relativeClass S) hg).1

theorem boundaryClass_pushforward :
    Specs.JointGeometry.GEO13_Fundamental.boundaryClass_pushforward.{u} := by
  intro q a M _ _ S
  rw [← boundaryClass_eq S]
  rw [P202.RelativeFundamentalClass.CollarLocalization.boundaryHomSucc_eq_connecting]
  let P := boundaryPair M (boundary S)
  let h := shortExact_of_degreewise_shortExact (sequence (chains F₂) P) (pairExact (boundary S))
  change homologyMap (inclusion (chains F₂) P) (q : ℤ)
    (h.δ ((q + 1 : ℕ) : ℤ) (q : ℤ) (by simp) (relativeClass S)) = 0
  exact congrArg (fun f => f (relativeClass S))
    (ShortComplex.ShortExact.δ_comp h ((q + 1 : ℕ) : ℤ) (q : ℤ) (by simp))

theorem relativeClass_of_boundary_empty :
    Specs.JointGeometry.GEO13_Fundamental.relativeClass_of_boundary_empty.{u} := by
  intro n a M _ _ S hB
  apply (relativeClass_spec S).2
  intro x
  let g : H F₂ (TopCat.of M) (n : ℤ) := closedClass S ⟨inferInstance, hB⟩
  change IsGenerator F₂ ((relativeHomologyFunctor F₂ (n : ℤ)).map
    (interiorPointMap (boundary S) x)
    (homologyMap (projection (chains F₂) (boundaryPair M (boundary S))) (n : ℤ) g))
  rw [P202.RelativeFundamentalClass.absoluteLocalization F₂ (boundary S) x n g,
    ← P202.RelativeFundamentalClass.CollarLocalization.absoluteLocalValues_eq_projection F₂ n g]
  exact (closedClass_spec S ⟨inferInstance, hB⟩).1 x.val

theorem zeroBoundary : Specs.JointGeometry.GEO13_Fundamental.zeroBoundary.{u} := by
  intro a M _ S
  exact ⟨JointGeometry.Smooth.boundaryZero S,
    P202.RelativeFundamentalClass.boundaryHom_zero_dimension F₂ (boundary S)
      (pairExact (boundary S))⟩

end JointGeometry.Fundamental
