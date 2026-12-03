import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.PointedRealizationComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

noncomputable section

open scoped Simplicial Topology unitInterval
open Set P202.Cellular KTheoryFoundations.Topology
open P202Specs.Topology.HomotopyExtension

universe u v w

namespace KTheoryFoundations.Plus

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The path followed by a point during a homotopy. -/
private def homotopyTrack {f g : C(X, Y)} (H : f.Homotopy g) (x : X) : Path (f x) (g x) where
  toFun t := H (t, x)
  continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
  source' := H.apply_zero x
  target' := H.apply_one x

/-- Deform a homotopy with contractible basepoint track to a homotopy fixing the basepoint.
Use the two ends and the basepoint axis as the extension subcomplex. -/
private theorem homotopicRel_of_contractibleTrack [CWStructure X] {x : X} {y : Y}
    (A : Subcomplex X) (hA : A.carrier = {x}) {f g : C(X, Y)}
    (hf : f x = y) (hg : g x = y) (H : f.Homotopy g)
    (L : ((homotopyTrack H x).cast hf.symm hg.symm).Homotopy (Path.refl y)) :
    f.HomotopicRel g {x} := by
  classical
  let := P202.Topology.CellularApproximation.Cylinder.cylinderCWStructure X
  obtain ⟨B, hB⟩ := P202.Topology.CellularApproximation.Cylinder.cylinderCW_relativeSubcomplex X A
  have memB (z : I × X) : z ∈ B.carrier ↔ z.1 = 0 ∨ z.1 = 1 ∨ z.2 = x := by
    rw [hB, cylinderRelativeSet, hA]
    rfl
  let F : I × B → Y := fun p =>
    if p.2.val.2 = x then L (p.1, p.2.val.1) else H p.2.val
  have onEnds (p : I × B) (hp : p.2.val.1 = 0 ∨ p.2.val.1 = 1) :
      F p = H p.2.val := by
    dsimp only [F]
    split_ifs with hx
    · rcases p with ⟨s, ⟨⟨t, z⟩, hz⟩⟩
      change z = x at hx
      subst z
      change t = 0 ∨ t = 1 at hp
      rcases hp with rfl | rfl
      · exact (L.source s).trans ((H.apply_zero x).trans hf).symm
      · exact (L.target s).trans ((H.apply_one x).trans hg).symm
    · rfl
  let ends : Set (I × B) := {p | p.2.val.1 ∈ ({0, 1} : Set I)}
  let axis : Set (I × B) := {p | p.2.val.2 = x}
  have ct : Continuous (fun p : I × B => p.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have cx : Continuous (fun p : I × B => p.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have closedEnds : IsClosed ends :=
    (isClosed_singleton (x := (0 : I))).union (isClosed_singleton (x := (1 : I))) |>.preimage ct
  have closedAxis : IsClosed axis := isClosed_singleton.preimage cx
  have cover : ends ∪ axis = univ := eq_univ_of_forall fun p =>
    ((memB p.2.val).mp p.2.property).elim (fun h => Or.inl (Or.inl h))
      (fun h => h.elim (fun ht => Or.inl (Or.inr ht)) Or.inr)
  have cEnds : ContinuousOn F ends :=
    (H.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.congr
      (fun p hp => onEnds p hp)
  have cAxis : ContinuousOn F axis :=
    (L.toHomotopy.continuous.comp (continuous_fst.prodMk ct)).continuousOn.congr
      (fun p hp => ite_eq_left (show p.2.val.2 = x from hp))
  have cF : Continuous F :=
    continuousOn_univ.mp (cover ▸ cEnds.union_of_isClosed cAxis closedEnds closedAxis)
  let terminal : C(B, Y) := ⟨fun p => F (1, p), cF.comp (continuous_const.prodMk continuous_id)⟩
  let deformation : (H.toContinuousMap.comp (subcomplexInclusion B)).Homotopy terminal :=
    { toFun := F
      continuous_toFun := cF
      map_zero_left := fun p => by
        change F (0, p) = H p.val
        dsimp only [F]
        split_ifs with hx
        · rcases p with ⟨⟨t, z⟩, hz⟩
          change z = x at hx
          subst z
          exact L.apply_zero t
        · rfl
      map_one_left := fun _ => rfl }
  obtain ⟨G, D, hD⟩ := P202.Topology.cwHomotopyExtension (I × X) Y B
    H.toContinuousMap terminal deformation
  have atTerminal (z : I × X) (hz : z ∈ B.carrier) : G z = F (1, ⟨z, hz⟩) :=
    (D.apply_one z).symm.trans (hD 1 ⟨z, hz⟩)
  let K : f.Homotopy g :=
    { toContinuousMap := G
      map_zero_left := fun z =>
        (atTerminal (0, z) ((memB _).mpr (Or.inl rfl))).trans
          ((onEnds _ (Or.inl rfl)).trans (H.apply_zero z))
      map_one_left := fun z =>
        (atTerminal (1, z) ((memB _).mpr (Or.inr (Or.inl rfl)))).trans
          ((onEnds _ (Or.inr rfl)).trans (H.apply_one z)) }
  refine ⟨{ toHomotopy := K, prop' := ?_ }⟩
  intro t z hz
  have hz' : z = x := hz
  subst z
  change G (t, x) = f x
  rw [atTerminal _ ((memB _).mpr (Or.inr (Or.inr rfl)))]
  change (if x = x then L (1, t) else H (t, x)) = f x
  rw [ite_eq_left rfl, L.apply_one]
  exact hf.symm

/-- Adjust an inverse at the target basepoint using the source inverse homotopy.
The new left inverse homotopy has a retraced basepoint track. -/
private theorem basedLeftInverse [CWStructure X] [CWStructure Y] {x : X} {y : Y}
    (A : Subcomplex X) (hA : A.carrier = {x})
    (B : Subcomplex Y) (hB : B.carrier = {y})
    (f : BasedMap x y) (g : C(Y, X))
    (H : (g.comp f.map).Homotopy (ContinuousMap.id X)) :
    ∃ g' : BasedMap y x, g.Homotopic g'.map ∧
      Nonempty ((g'.comp f).BasedHomotopy (.id x)) := by
  let p : Path (g y) x :=
    (homotopyTrack H x).cast (congrArg g f.point.symm) rfl
  let terminal : C(B, X) := ContinuousMap.const _ x
  let prescribed : (g.comp (subcomplexInclusion B)).Homotopy terminal :=
    { toFun := fun z => p z.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun z => by
        have hz : z.val = y := by
          exact mem_singleton_iff.mp ((Set.ext_iff.mp hB z.val).mp z.property)
        exact p.source.trans (congrArg g hz.symm)
      map_one_left := fun _ => p.target }
  obtain ⟨g', G, hG⟩ :=
    P202.Topology.cwHomotopyExtension Y X B g terminal prescribed
  have hy : y ∈ B.carrier := by rw [hB]; exact mem_singleton y
  have trackG (t : I) : G (t, y) = p t := hG t ⟨y, hy⟩
  have hg' : g' y = x := (G.apply_one y).symm.trans ((trackG 1).trans p.target)
  let gBased : BasedMap y x := ⟨g', hg'⟩
  refine ⟨gBased, ⟨G⟩, ?_⟩
  let K := (G.symm.compContinuousMap f.map).trans H
  have hK : ((homotopyTrack K x).cast (((congrArg g' f.point).trans hg').symm) rfl) = p.symm.trans p := by
    ext t
    change K (t, x) = (p.symm.trans p) t
    dsimp only [K]
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs
    · simp only [ContinuousMap.Homotopy.compContinuousMap_apply, ContinuousMap.Homotopy.symm_apply]
      rw [f.point]
      exact trackG _
    · rfl
  change (g'.comp f.map).HomotopicRel (ContinuousMap.id X) {x}
  refine homotopicRel_of_contractibleTrack A hA (y := x)
    ((congrArg g' f.point).trans hg') rfl K ?_
  exact (Path.Homotopy.reflSymmTrans p).symm.cast hK.symm rfl

private def basedHomotopyPrecomp {x : X} {y : Y} {z : Z}
    {f g : BasedMap y z} (H : f.BasedHomotopy g) (k : BasedMap x y) :
    (f.comp k).BasedHomotopy (g.comp k) where
  toHomotopy := H.toHomotopy.compContinuousMap k.map
  prop' t a ha := by
    have ha' : a = x := ha
    subst a
    exact H.eq_fst t (show k.map x ∈ {y} from k.point)

/-- Whitehead's theorem for realizations pointed at vertices, with the original forward map. -/
theorem pointedRealizationComparison :
    PointedRealizationComparisonSpec.pointedRealizationComparison.{u,v} := by
  intro X Y x y f hf
  let := realizationCWStructure X
  let := realizationCWStructure Y
  obtain ⟨A, hA⟩ := realizationVertexSubcomplex x
  obtain ⟨B, hB⟩ := realizationVertexSubcomplex y
  obtain ⟨g, ⟨H⟩, ⟨J⟩⟩ := realizationWhitehead f.map hf
  obtain ⟨g', ⟨G⟩, ⟨L⟩⟩ := basedLeftInverse A hA B hB f g H
  have J' : (f.map.comp g'.map).Homotopy (ContinuousMap.id _) :=
    ((ContinuousMap.Homotopy.refl f.map).comp G.symm).trans J
  obtain ⟨k, _, ⟨M⟩⟩ := basedLeftInverse B hB A hA g' f.map J'
  have fk : f.BasedHomotopy k := by
    have H₁ := (basedHomotopyPrecomp M f).symm
    have H₂ := L.compContinuousMap k.map
    exact H₁.trans H₂
  exact ⟨⟨f, g', L, (basedHomotopyPrecomp fk g').trans M⟩, rfl⟩

end KTheoryFoundations.Plus
