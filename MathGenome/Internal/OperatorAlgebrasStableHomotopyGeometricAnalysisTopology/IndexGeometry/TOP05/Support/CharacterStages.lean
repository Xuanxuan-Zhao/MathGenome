import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CharacterStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuRelativeTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_4

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.CharacterStages
open Products ProductSpec PeriodicSpec PeriodicTheory BundleKSpec GluingSpec
open PeriodicTheory.GradedComparison
open P202.Cellular JointTopology.Homotopy
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

lemma descend {P Q : Pair.{0}} {X Y Z : B} [CompactSpace Y] [T2Space Y]
    {p : P.space → X} {q : Q.space → Y} (a : Model P X p) (b : Model Q Y q)
    (f : C(P.space × Q.space,Z))
    (h : ∀ x y, x ∈ P.sub ∨ y ∈ Q.sub → f (x,y) = Z.point) :
    ∃ F : C(X × Y,Z), (∀ x, F (x,Y.point) = Z.point) ∧
      (∀ y, F (X.point,y) = Z.point) ∧ ∀ x y, F (p x,q y) = f (x,y) := by
  let g : C(Q.space × P.space,Z) := f.comp ⟨Prod.swap,continuous_swap⟩
  obtain ⟨l,hl,el⟩ := b.lift g.curry (ContinuousMap.const _ Z.point)
    (fun y hy => ContinuousMap.ext fun x => h x y (.inr hy))
  let k : C(P.space × Y,Z) := ⟨fun z => l z.2 z.1,by fun_prop⟩
  obtain ⟨r,hr,er⟩ := a.lift k.curry (ContinuousMap.const _ Z.point) (by
    intro x hx
    apply ContinuousMap.ext
    intro y
    change l y x = Z.point
    rcases b.onto y with rfl|⟨v,rfl⟩
    · rw [el]; rfl
    rw [hl]; exact h x v (.inl hx))
  refine ⟨r.uncurry,?_,?_,?_⟩
  · intro x
    change r x Y.point = Z.point
    rcases a.onto x with rfl|⟨u,rfl⟩
    · rw [er]; rfl
    rw [hr]
    change l Y.point u = _
    rw [el]; rfl
  · intro y
    change r X.point y = _
    rw [er]; rfl
  · intro x y
    change r (p x) (q y) = _
    rw [hr]
    change l (q y) x = _
    rw [hl]; rfl

def combine (P Q : Pair.{0}) (i j : ℕ) :
    C((cube P i).space × (cube Q j).space,(cube (prod P Q) (i+j)).space) :=
  ⟨fun z => (Fin.append z.1.1 z.2.1,z.1.2,z.2.2),
    (continuous_pi fun k => by
      cases k using Fin.addCases with
      | left a => simp only [Fin.append_left]; exact (continuous_apply a).comp continuous_fst.fst
      | right a => simp only [Fin.append_right]; exact (continuous_apply a).comp continuous_snd.fst).prodMk
        (continuous_fst.snd.prodMk continuous_snd.snd)⟩

lemma geometry (P Q : Pair.{0}) (i j : ℕ) :
    let X := suspended i (space P)
    let Y := suspended j (space Q)
    let Z := suspended (i+j) (space (prod P Q))
    ∃ F : C(X × Y,Z), (∀ x, F (x,Y.point) = Z.point) ∧
      (∀ y, F (X.point,y) = Z.point) ∧
      ∀ x y, F (label P i x,label Q j y) =
        label (prod P Q) (i+j) (combine P Q i j (x,y)) := by
  apply descend (cubeModel P i) (cubeModel Q j)
    ((ins (prod P Q) (i+j)).comp (combine P Q i j))
  intro x y h
  apply (cubeModel (prod P Q) (i+j)).base
  rcases h with (⟨k,hk⟩|hx)|(⟨k,hk⟩|hy)
  · exact .inl ⟨k.castAdd j,by simpa only [combine,ContinuousMap.coe_mk,Fin.append_left] using hk⟩
  · exact .inr (.inl hx)
  · exact .inl ⟨k.natAdd i,by simpa only [combine,ContinuousMap.coe_mk,Fin.append_right] using hk⟩
  · exact .inr (.inr hy)

lemma split_combine (P Q : Pair.{0}) (i j : ℕ) x y :
    split P Q i j (combine P Q i j (x,y)) = (x,y) := by
  exact Prod.ext (Prod.ext (funext fun _ => Fin.append_left _ _ _) rfl)
    (Prod.ext (funext fun _ => Fin.append_right _ _ _) rfl)

lemma square (P Q : Pair.{0}) (i j : ℕ)
    (F : C(suspended i (space P) × suspended j (space Q),suspended (i+j) (space (prod P Q))))
    (a : ∀ x, F (x,(suspended j (space Q)).point) = (suspended (i+j) (space (prod P Q))).point) (b : ∀ y, F ((suspended i (space P)).point,y) = (suspended (i+j) (space (prod P Q))).point)
    (c : ∀ x y, F (label P i x,label Q j y) =
      label (prod P Q) (i+j) (combine P Q i j (x,y)))
    (g : BasedMap (suspended (i+j) (space (prod P Q)))
      (space (prod (axis (suspended i (space P))) (axis (suspended j (space Q))))))
    (e : ∀ u, g (label (prod P Q) (i+j) u) =
      collapse (prod (axis (suspended i (space P))) (axis (suspended j (space Q)))).sub (prod (axis (suspended i (space P))) (axis (suspended j (space Q)))).closed (label P i (split P Q i j u).1,label Q j (split P Q i j u).2)) :
    g.hom.comp F = collapse (prod (axis (suspended i (space P))) (axis (suspended j (space Q)))).sub (prod (axis (suspended i (space P))) (axis (suspended j (space Q)))).closed := by
  let M := prod (axis (suspended i (space P))) (axis (suspended j (space Q)))
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  change g (F (x,y)) = collapse M.sub M.closed (x,y)
  rcases (cubeModel P i).onto x with rfl|⟨u,rfl⟩
  · rw [b,g.point_eq]; symm; apply (spaceModel M).base; exact .inl rfl
  rcases (cubeModel Q j).onto y with rfl|⟨v,rfl⟩
  · rw [a,g.point_eq]; symm; apply (spaceModel M).base; exact .inr rfl
  change g (F (label P i u,label Q j v)) = _
  rw [c,e,split_combine]; rfl

open ProductOperator
theorem stage : CharacterStagesSpec.Stage times compareK pullback multiply := by
  intro P Q _ _ _ i j _ _ X Y Z
  obtain ⟨F,a,b,c⟩ := geometry P Q i j
  refine ⟨F,a,b,fun v w x y => c (v,x) (w,y),?_⟩
  intro _ _ _ _ _ _ l r d hl hr hd x y
  obtain ⟨g,k,⟨p,hp,hk⟩,e,h⟩ := paired P Q i j
  have sq := square P Q i j F a b c g e
  obtain ⟨z,hz,ht⟩ := h x y
  have ep := (BundleGroup.pull g.hom).unique hp (pb_of _)
  have ed := (BundleGroup.pull F).unique hd (pb_of _)
  subst p d
  rw [hz]
  change pb F (Products.sign i j • (k z).val) = _
  rw [map_zsmul,hk,pb_comp,sq,ht l r _ hl hr (pb_of _)]

open private compact_meets_finitely_many_cells from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

lemma finiteSmash {X Z : B} [CompactSpace X] [T2Space X] [CompactSpace Z] [T2Space Z]
    (hx : FiniteBased X) (F : C(X × X,Z)) (sur : Function.Surjective F)
    (base : ∀ u, u ∈ (prod (axis X) (axis X)).sub → F u = Z.point)
    (g : BasedMap Z (space (prod (axis X) (axis X))))
    (sq : g.hom.comp F = collapse (prod (axis X) (axis X)).sub (prod (axis X) (axis X)).closed) :
    FiniteBased Z := by
  let M := prod (axis X) (axis X)
  let C := hx.2.some
  let : CWStructure X := C.val
  have hf : Finite (Σ n, Cell X n) := by
    apply Set.finite_univ_iff.mp
    apply (compact_meets_finitely_many_cells (Set.univ : Set X) isCompact_univ).subset
    intro d _
    exact ⟨_,Set.mem_univ _,⟨⟨0,Metric.mem_ball_self (by norm_num)⟩,rfl⟩⟩
  obtain ⟨i,hi⟩ := C.property
  let := KuRelativeTensor.productCW X X
  obtain ⟨A,hA⟩ := KuRelativeTensor.wedge hi hi
  change A.carrier = M.sub at hA
  let a : A := ⟨(X.point,X.point),by rw [hA]; exact .inl rfl⟩
  let q : C(M.space,HCWQuotient.Collapse M.sub) :=
    ⟨HCWQuotient.proj M.sub,continuous_quotient_mk'⟩
  obtain ⟨l,hl,_⟩ := (spaceModel M).lift q (q a.val)
    (fun x h => Quotient.sound (s := HCWQuotient.rel M.sub) (.inr ⟨h,.inl rfl⟩))
  have hp : HCWQuotient.Presents A.carrier F := by
    rw [hA]
    refine ⟨F.continuous.isClosedMap.isQuotientMap F.continuous sur,fun u v => ⟨?_,?_⟩⟩
    · intro h
      have e : collapse M.sub M.closed u = collapse M.sub M.closed v := by
        rw [← sq]; exact congrArg g.hom h
      exact Quotient.exact (s := HCWQuotient.rel M.sub)
        ((hl u).symm.trans ((congrArg l e).trans (hl v)))
    · rintro (rfl|⟨hu,hv⟩)
      · rfl
      exact (base u hu).trans (base v hv).symm
  obtain ⟨D,e,he,_⟩ := HCWQuotient.quotient A a F hp
  let : CWStructure Z := D
  let z : OpenDisk 0 := ⟨0,by simp⟩
  exact ⟨inferInstance,⟨⟨D,e 0 (.inl ⟨rfl⟩),z,by rw [← base a.val (.inl rfl)]; exact he _⟩⟩⟩

lemma finiteSquare (P : Pair.{0}) (h : FiniteBased (space P)) :
    FiniteBased (space (prod P P)) := by
  obtain ⟨F,a,b,c⟩ := geometry P P 0 0
  obtain ⟨g,_,_,e,_⟩ := paired P P 0 0
  refine finiteSmash h F ?_ ?_ g (square P P 0 0 F a b c g e)
  · intro z
    rcases (spaceModel (prod P P)).onto z with rfl|⟨⟨x,y⟩,rfl⟩
    · exact ⟨(_, _),a (space P).point⟩
    exact ⟨_,c (0,x) (0,y)⟩
  · rintro ⟨x,y⟩ (hx|hy)
    · change x = (space P).point at hx
      subst x; exact b y
    · change y = (space P).point at hy
      subst y; exact a x

theorem stages : CharacterStagesSpec.result := by
  obtain ⟨w,hw⟩ := multiplication
  exact ⟨finiteSquare,times,raise,chart,maps,sigmaKU,tensorRing,extension,PeriodicTheory.pairs,spheres,
    realized,periodicity,nicePair,compareK,pullback,multiply,internal,w,concreteLaws,
    graded,pairMaps,coefficients,stage,
    fun P Q q v i j l k o x y => (hw P Q q v i j l k o x y).2,internal_stage⟩

end IndexGeometry.TOP05.CharacterStages
