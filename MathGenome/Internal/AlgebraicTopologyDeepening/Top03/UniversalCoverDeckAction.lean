import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.UniversalCoverDeckAction
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.CWCoveringHypotheses
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.SingularSimplexLifts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringClassification
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace Top03.UniversalCoverDeckAction

open CategoryTheory Opposite P202.Cellular P202Specs.Topology
open P202Specs.SingularChains (Simplex simplexEquiv chainMap boundary)
open Top03.SingularSimplexLifts
open scoped Simplicial
open Path.Homotopic.Quotient (trans_assoc trans_refl refl_trans trans_symm symm_trans)

universe u v
variable {X : Type u} [TopologicalSpace X] {b : X}

theorem universalCover : Top03Specs.UniversalCoverDeckAction.universalCover.{u,v} := by
  intro X _ _ _ b
  obtain ⟨hloc, hsemi⟩ := CWCoveringHypotheses.localCoveringConditions X
  let : LocallyPathConnectedSpace X := hloc
  let : PathConnectedSpace X := ⟨⟨b⟩, CWCoveringHypotheses.joinedOfPreconnected X⟩
  exact P202.Topology.CoveringClassification.universalCover X hsemi b

open private eq_of_bottom_rel from MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.UniversalCoverDeckAction

theorem pathClassBijective : Top03Specs.UniversalCoverDeckAction.pathClassBijective.{u} := by
  intro X _ b x
  constructor
  · intro a c h
    exact eq_of_bottom_rel
      ((P202.Topology.SubgroupCoverConstruction.mkClass_eq_iff ⊥ a c).mp
        (congrArg Subtype.val h))
  · rintro ⟨⟨z, q⟩, hz⟩
    change z = x at hz
    subst z
    induction q using Quotient.inductionOn with
    | _ a => exact ⟨a, rfl⟩

theorem deckPathClass : Top03Specs.UniversalCoverDeckAction.deckPathClass.{u} := by
  intro X _ b x a g
  rfl

private theorem coverPoint_induction {p : Cover b → Prop}
    (h : ∀ (x : X) (a : PathClass b x), p (pathPoint a).val) (q : Cover b) : p q := by
  obtain ⟨a, ha⟩ := (pathClassBijective b (endpoint b q)).2 ⟨q, rfl⟩
  have heq : (pathPoint a).val = q := congrArg Subtype.val ha
  rw [← heq]
  exact h _ a

theorem rightAction : Top03Specs.UniversalCoverDeckAction.rightAction.{u} := by
  intro X _ b
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · apply coverPoint_induction
    intro x a
    rw [deckPathClass]
    exact congrArg (fun c : PathClass b x => (pathPoint c).val) (refl_trans a)
  · intro q g h
    induction q using coverPoint_induction with
    | h x a =>
      rw [deckPathClass, deckPathClass, deckPathClass]
      change (pathPoint (h.toPath.trans (g.toPath.trans a))).val =
        (pathPoint ((h.toPath.trans g.toPath).trans a)).val
      rw [trans_assoc]

private theorem rightPoint_inv (q : Cover b) (g : FundamentalGroup X b) :
    rightPoint (rightPoint q g) g⁻¹ = q := by
  rw [(rightAction b).2.1, mul_inv_cancel, (rightAction b).1]

private theorem sheet_rightPoint_mem {x : X} {a : PathClass b x} {U : Set X}
    {q : Cover b} (hq : q ∈ SubgroupCover.sheet ⊥ a U) (g : FundamentalGroup X b) :
    rightPoint q g ∈ SubgroupCover.sheet ⊥ (g.toPath.trans a) U := by
  obtain ⟨η, hη, heq⟩ := hq
  refine ⟨η, hη, ?_⟩
  change (pathPoint ((g.toPath.trans a).trans (Path.Homotopic.Quotient.mk η))).val =
    rightPoint q g
  rw [trans_assoc, ← deckPathClass]
  exact congrArg (fun v : Cover b => rightPoint v g) heq

theorem continuousDeck : Top03Specs.UniversalCoverDeckAction.continuousDeck.{u} := by
  intro X _ b g
  change @Continuous (Cover b) (Cover b) inferInstance
    (TopologicalSpace.generateFrom (SubgroupCover.sheets (⊥ : Subgroup (Pi1 X b))))
    (fun q : Cover b => rightPoint q g)
  rw [continuous_generateFrom_iff]
  rintro _ ⟨x, a, U, hU, hx, rfl⟩
  have hp : (fun q : Cover b => rightPoint q g) ⁻¹' SubgroupCover.sheet ⊥ a U =
      SubgroupCover.sheet ⊥ (g⁻¹.toPath.trans a) U := by
    ext q
    constructor
    · intro h
      simpa only [rightPoint_inv] using sheet_rightPoint_mem h g⁻¹
    · intro h
      have hh := sheet_rightPoint_mem h g
      change rightPoint q g ∈ SubgroupCover.sheet ⊥ (g.toPath.trans (g.toPath.symm.trans a)) U at hh
      change rightPoint q g ∈ SubgroupCover.sheet ⊥ a U
      simpa only [← trans_assoc, trans_symm, refl_trans] using hh
  rw [hp]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, g⁻¹.toPath.trans a, U, hU, hx, rfl⟩

theorem deckHomeomorphism : Top03Specs.UniversalCoverDeckAction.deckHomeomorphism.{u} := by
  intro X _ b g
  let F : Cover b ≃ₜ Cover b :=
    { toFun := fun q => rightPoint q g
      invFun := fun q => rightPoint q g⁻¹
      left_inv := fun q => rightPoint_inv q g
      right_inv := fun q => by simpa only [inv_inv] using rightPoint_inv q g⁻¹
      continuous_toFun := continuousDeck b g
      continuous_invFun := continuousDeck b g⁻¹ }
  exact ⟨F, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem pointTorsor : Top03Specs.UniversalCoverDeckAction.pointTorsor.{u} := by
  intro X _ b x q r
  obtain ⟨a, rfl⟩ := (pathClassBijective b x).2 q
  obtain ⟨c, rfl⟩ := (pathClassBijective b x).2 r
  refine ⟨FundamentalGroup.fromPath (c.trans a.symm), ?_, ?_⟩
  · dsimp only
    rw [deckPathClass]
    change (pathPoint ((c.trans a.symm).trans a)).val = (pathPoint c).val
    rw [trans_assoc, symm_trans, trans_refl]
  · intro g hg
    rw [deckPathClass] at hg
    have heq : g.toPath.trans a = c := (pathClassBijective b x).1 (Subtype.ext hg)
    have hloop := congrArg (fun d : PathClass b x => d.trans a.symm) heq
    have h' : g.toPath = c.trans a.symm := by
      simpa only [trans_assoc, trans_symm, trans_refl] using hloop
    exact congrArg FundamentalGroup.fromPath h'

private theorem rightSimplex_apply (hc : DeckContinuous b) (n : ℕ)
    (s : Simplex (CoverCat b) n) (g : FundamentalGroup X b)
    (x : SingularSimplexLifts.StandardSimplex n) :
    simplexEquiv (CoverCat b) n (rightSimplex hc s g) x =
      rightPoint (simplexEquiv (CoverCat b) n s x) g := by
  simp only [rightSimplex, postcompose, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  rfl

private theorem rightSimplex_vertex (hc : DeckContinuous b) (n : ℕ)
    (s : Simplex (CoverCat b) n) (g : FundamentalGroup X b) (i : Fin (n + 1)) :
    vertex (rightSimplex hc s g) i = rightPoint (vertex s i) g :=
  rightSimplex_apply hc n s g _

theorem simplexAction : Top03Specs.UniversalCoverDeckAction.simplexAction.{u} := by
  intro X _ b hc n
  refine ⟨?_, ?_, ?_⟩
  · intro s
    apply (simplexEquiv (CoverCat b) n).injective
    apply ContinuousMap.ext
    intro x
    rw [rightSimplex_apply, (rightAction b).1]
  · intro s g h
    apply (simplexEquiv (CoverCat b) n).injective
    apply ContinuousMap.ext
    intro x
    rw [rightSimplex_apply hc n (rightSimplex hc s g) h,
      rightSimplex_apply hc n s g, rightSimplex_apply hc n s (g * h), (rightAction b).2.1]
  · intro s t g x
    rw [rightSimplex_apply, (rightAction b).2.2]
    exact t.property x

theorem simplexTorsor : Top03Specs.UniversalCoverDeckAction.simplexTorsor.{u} := by
  intro X _ _ _ b hc n s
  have hp := (universalCover.{u,u} X b).1
  have hLift := initialLift_bijective (E := CoverCat b) (endpoint b) hp s
  constructor
  · obtain ⟨e, he⟩ := hp.1 (vertex s 0)
    obtain ⟨t, _⟩ := hLift.2 ⟨e, he⟩
    exact ⟨t⟩
  · intro t v
    obtain ⟨g, hg, hgUnique⟩ := pointTorsor b (vertex s 0)
      (initialLift (E := CoverCat b) (endpoint b) s t)
      (initialLift (E := CoverCat b) (endpoint b) s v)
    let tg : Lifts (E := CoverCat b) (endpoint b) s :=
      ⟨rightSimplex hc t.val g, (simplexAction b hc n).2.2 s t g⟩
    refine ⟨g, ?_, ?_⟩
    · change tg.val = v.val
      apply congrArg Subtype.val
      apply hLift.1
      apply Subtype.ext
      change vertex (rightSimplex hc t.val g) 0 = vertex v.val 0
      rw [rightSimplex_vertex]
      exact hg
    · intro h hh
      apply hgUnique h
      change rightPoint (vertex t.val 0) h = vertex v.val 0
      rw [← rightSimplex_vertex hc n t.val h, hh]

theorem rightChainOnSimplex : Top03Specs.UniversalCoverDeckAction.rightChainOnSimplex.{u} := by
  intro X _ b hc n s g k
  change ((chainMap ℤ ℤ (TopCat.ofHom (deckMap hc g))).f n).hom (Finsupp.single s k) = _
  rw [P202.SingularChains.chainMap_single]
  congr 1

private theorem rightChain_one (hc : DeckContinuous b) (n : ℕ) :
    rightChain hc n 1 = 1 := by
  have h : deckMap hc 1 = ContinuousMap.id (Cover b) :=
    ContinuousMap.ext (rightAction b).1
  unfold rightChain
  rw [h, TopCat.ofHom_id, P202.SingularChains.chainMap_id]
  rfl

private theorem rightChain_mul (hc : DeckContinuous b) (n : ℕ)
    (g h : FundamentalGroup X b) : rightChain hc n (g * h) =
      rightChain hc n h * rightChain hc n g := by
  have eq : deckMap hc (g * h) = (deckMap hc h).comp (deckMap hc g) :=
    ContinuousMap.ext (fun q => ((rightAction b).2.1 q g h).symm)
  unfold rightChain
  rw [eq, TopCat.ofHom_comp, P202.SingularChains.chainMap_comp]
  rfl

private theorem rightChain_commutes (hc : DeckContinuous b) (n : ℕ) (g : FundamentalGroup X b)
    (c : CoverChains b (n+1)) :
    boundary ℤ ℤ (CoverCat b) n (rightChain hc (n+1) g c) =
      rightChain hc n g (boundary ℤ ℤ (CoverCat b) n c) := by
  exact congrArg (fun f => ModuleCat.Hom.hom f c)
    (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom (deckMap hc g)) n)

private def rightGroupHom (hc : DeckContinuous b) (n : ℕ) :
    FundamentalGroup X b →* (Module.End ℤ (CoverChains b n))ᵐᵒᵖ where
  toFun g := MulOpposite.op (rightChain hc n g)
  map_one' := congrArg MulOpposite.op (rightChain_one hc n)
  map_mul' g h := congrArg MulOpposite.op (rightChain_mul hc n g h)

private def leftGroupHom (hc : DeckContinuous b) (n : ℕ) :
    FundamentalGroup X b →* Module.End ℤ (CoverChains b n) where
  toFun g := rightChain hc n g⁻¹
  map_one' := by simpa only [inv_one] using rightChain_one hc n
  map_mul' g h := by
    change rightChain hc n (g * h)⁻¹ = rightChain hc n g⁻¹ * rightChain hc n h⁻¹
    rw [mul_inv_rev, rightChain_mul]

private def rightGroupRingLift (hc : DeckContinuous b) (n : ℕ) :
    GroupRing b →ₐ[ℤ] (Module.End ℤ (CoverChains b n))ᵐᵒᵖ :=
  MonoidAlgebra.lift _ _ _ (rightGroupHom hc n)

private def rightRingHom (hc : DeckContinuous b) (n : ℕ) :
    (GroupRing b)ᵐᵒᵖ →+* Module.End ℤ (CoverChains b n) :=
  (RingEquiv.opOp _).symm.toRingHom.comp (RingHom.op (rightGroupRingLift hc n).toRingHom)

private def leftAlgHom (hc : DeckContinuous b) (n : ℕ) :
    GroupRing b →ₐ[ℤ] Module.End ℤ (CoverChains b n) :=
  MonoidAlgebra.lift _ _ _ (leftGroupHom hc n)

private theorem rightRingHom_generator (hc : DeckContinuous b) (n : ℕ)
    (g : FundamentalGroup X b) :
    rightRingHom hc n (MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X b) g)) =
      rightChain hc n g := by
  change ((MonoidAlgebra.lift _ _ _ (rightGroupHom hc n))
    (MonoidAlgebra.of ℤ (FundamentalGroup X b) g)).unop = _
  rw [MonoidAlgebra.lift_of]
  rfl

private theorem leftAlgHom_generator (hc : DeckContinuous b) (n : ℕ)
    (g : FundamentalGroup X b) :
    leftAlgHom hc n (MonoidAlgebra.of ℤ (FundamentalGroup X b) g) =
      rightChain hc n g⁻¹ :=
  MonoidAlgebra.lift_of (leftGroupHom hc n) g

/-- An integral linear extension commutes with the boundary once its group
elements do. -/
private theorem boundary_linear_extension
    (ρ : ∀ n, GroupRing b →ₗ[ℤ] Module.End ℤ (CoverChains b n)) (n : ℕ)
    (hρ : ∀ g : FundamentalGroup X b, ∀ c : CoverChains b (n+1),
      boundary ℤ ℤ (CoverCat b) n (ρ (n+1) (MonoidAlgebra.of ℤ _ g) c) =
        ρ n (MonoidAlgebra.of ℤ _ g) (boundary ℤ ℤ (CoverCat b) n c))
    (r : GroupRing b) (c : CoverChains b (n+1)) :
    boundary ℤ ℤ (CoverCat b) n (ρ (n+1) r c) =
      ρ n r (boundary ℤ ℤ (CoverCat b) n c) := by
  let d : CoverChains b (n+1) →ₗ[ℤ] CoverChains b n := boundary ℤ ℤ (CoverCat b) n
  change d (ρ (n+1) r c) = ρ n r (d c)
  induction r using MonoidAlgebra.induction_on with
  | of g => exact hρ g c
  | add r s hr hs =>
    rw [map_add, map_add]
    change d (ρ (n+1) r c + ρ (n+1) s c) = ρ n r (d c) + ρ n s (d c)
    rw [map_add, hr, hs]
  | smul k r hr =>
    rw [map_smul, map_smul]
    change d (k • ρ (n+1) r c) = k • ρ n r (d c)
    rw [map_smul, hr]

theorem chainActions : Top03Specs.UniversalCoverDeckAction.chainActions.{u} := by
  intro X _ b hc
  refine ⟨{
    right := rightRingHom hc
    left := leftAlgHom hc
    right_generator := rightRingHom_generator hc
    left_generator := leftAlgHom_generator hc
    right_int := ?_
    right_boundary := ?_
    left_boundary := ?_ }⟩
  · intro n k c
    change ((rightGroupRingLift hc n) (algebraMap ℤ (GroupRing b) k)).unop c = _
    rw [(rightGroupRingLift hc n).commutes]
    exact Module.End.intCast_apply k c
  · intro n r c
    let ρ (i : ℕ) : GroupRing b →ₗ[ℤ] Module.End ℤ (CoverChains b i) :=
      ((rightRingHom hc i).toAddMonoidHom.comp MulOpposite.opAddEquiv.toAddMonoidHom).toIntLinearMap
    refine boundary_linear_extension ρ n ?_ r.unop c
    intro g d
    change boundary ℤ ℤ (CoverCat b) n
        (rightRingHom hc (n+1) (MulOpposite.op (MonoidAlgebra.of ℤ _ g)) d) =
      rightRingHom hc n (MulOpposite.op (MonoidAlgebra.of ℤ _ g))
        (boundary ℤ ℤ (CoverCat b) n d)
    rw [rightRingHom_generator, rightRingHom_generator]
    exact rightChain_commutes hc n g d
  · intro n r c
    refine boundary_linear_extension (fun i => (leftAlgHom hc i).toLinearMap) n ?_ r c
    intro g d
    change boundary ℤ ℤ (CoverCat b) n (leftAlgHom hc (n+1) (MonoidAlgebra.of ℤ _ g) d) =
      leftAlgHom hc n (MonoidAlgebra.of ℤ _ g) (boundary ℤ ℤ (CoverCat b) n d)
    rw [leftAlgHom_generator, leftAlgHom_generator]
    exact rightChain_commutes hc n g⁻¹ d

end Top03.UniversalCoverDeckAction
