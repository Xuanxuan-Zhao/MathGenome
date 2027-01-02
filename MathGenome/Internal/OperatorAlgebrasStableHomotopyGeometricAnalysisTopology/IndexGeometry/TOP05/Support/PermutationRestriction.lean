import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SimplicialFiberCriterion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationRestriction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableTests
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cellular

noncomputable section
open CategoryTheory JointTopology.Homotopy JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.PermutationRestriction
open OrthogonalSpec ConvolutionSpec PermutationSpec
universe u

theorem singularWeak {X Y : TopCat.{u}} (f : X ⟶ Y) :
    weak (TopCat.toSSet.map f) ↔ HPi.Spec.weakEquivalence f.hom := by
  have hx := (Cellular.singularCounit.1 X).2
  have hy := (Cellular.singularCounit.1 Y).2
  constructor
  · intro h
    apply (HWeakLaws.twoOfThree _ f.hom).2.2 hx
    rw [← TopCat.hom_comp, ← Cellular.singularCounit.2 f]
    exact (HWeakLaws.twoOfThree _ _).1 h hy
  · intro h
    apply (HWeakLaws.twoOfThree _ _).2.1 hy
    rw [← TopCat.hom_comp, Cellular.singularCounit.2 f]
    exact (HWeakLaws.twoOfThree _ _).1 hx h

theorem createsLevel {A B : Sp.{u}} (f : A ⟶ B) :
    LevelSpec.weak LevelSpec.orth f ↔ levelWeak (U.map f) := by
  exact forall_congr' fun n =>
    (singularWeak (TopCat.ofHom ((show Map A B from f).level n).hom)).symm


def realizationAt (n : ℕ) : SimSpec.{u} ⥤ TopCat.{u} :=
  (show SimSpec.{u} ⥤ SSet.{u} from
    { obj := fun X => (X.level n).obj
      map := fun f => (show Hom _ _ from f).app n
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }) ⋙ SSet.toTop

/-- Unbased homotopy classes of maps out of T. -/
def classes (T : TopCat.{u}) : TopCat.{u} ⥤ Type u where
  obj X := Quotient (⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩ :
    Setoid C(T,X))
  map f := TypeCat.ofHom (Quotient.map (fun a => f.hom.comp a)
    (fun _ _ h => (ContinuousMap.Homotopic.refl _).comp h))
  map_id X := by
    ext x
    exact Quotient.inductionOn x (fun _ => rfl)
  map_comp f g := by
    ext x
    exact Quotient.inductionOn x (fun _ => rfl)

lemma inverseClasses {X Y : TopCat.{u}} (f : X ⟶ Y)
    (h : P202Specs.Topology.HasHomotopyInverse f.hom) (T : TopCat.{u}) :
    IsIso ((classes T).map f) := by
  obtain ⟨g,l,r⟩ := h
  refine ⟨⟨(classes T).map (TopCat.ofHom g),?_,?_⟩⟩
  · ext x
    exact Quotient.inductionOn x (fun a => Quotient.sound (l.comp (.refl a)))
  · ext x
    exact Quotient.inductionOn x (fun a => Quotient.sound (r.comp (.refl a)))

lemma weakOfClasses {X Y : TopCat.{u}} (f : X ⟶ Y)
    (h : ∀ T, IsIso ((classes T).map f)) : HPi.Spec.weakEquivalence f.hom := by
  obtain ⟨g,hg⟩ := ((isIso_iff_bijective _).mp (h Y)).2
    (Quotient.mk _ (ContinuousMap.id Y))
  obtain ⟨g,rfl⟩ := Quotient.exists_rep g
  have r : (f.hom.comp g).Homotopic (ContinuousMap.id Y) := Quotient.exact hg
  apply HWeakLaws.ofHomotopyInverse
  refine ⟨g,?_,r⟩
  have e : (classes X).map f (Quotient.mk _ (g.comp f.hom)) =
      (classes X).map f (Quotient.mk _ (ContinuousMap.id X)) :=
    Quotient.sound (r.comp (.refl f.hom))
  exact Quotient.exact (((isIso_iff_bijective _).mp (h X)).1 e)

theorem weakOfIso {A B : SimSpec.{u}} (f : A ⟶ B)
    (hf : IsIso (levelWeak.Q.map f)) : levelWeak f := by
  intro n
  apply weakOfClasses ((realizationAt n).map f)
  intro T
  let F := realizationAt n ⋙ classes T
  have hi : levelWeak.IsInvertedBy F := by
    intro X Y g hg
    let _ : P202.Cellular.CWStructure ((realizationAt n).obj X) := KTheoryFoundations.Topology.realizationCWStructure (X.level n).obj
    let _ : P202.Cellular.CWStructure ((realizationAt n).obj Y) := KTheoryFoundations.Topology.realizationCWStructure (Y.level n).obj
    exact inverseClasses ((realizationAt n).map g) (C2_3.whitehead _ (hg n)) T
  exact (NatIso.isIso_map_iff (Localization.fac _ hi levelWeak.Q) f).mp
    ((Localization.lift F hi levelWeak.Q).map_isIso (levelWeak.Q.map f))

theorem stableOmega {X Y : SimSpec.{u}} (f : X ⟶ Y) (hx : omega X) (hy : omega Y) :
    stable f ↔ levelWeak f := by
  let L := levelWeak.{u}.Q
  constructor
  · intro ht
    obtain ⟨g,hg⟩ := (ht X hx).2 (𝟙 _)
    change L.map f ≫ g = 𝟙 _ at hg
    apply weakOfIso
    refine ⟨⟨g,hg,?_⟩⟩
    apply (ht Y hy).1
    change L.map f ≫ g ≫ L.map f = L.map f ≫ 𝟙 _
    rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]
  · intro hf Z _
    have : IsIso (L.map f) := levelWeak.Q_inverts f hf
    exact ⟨fun _ _ e => (cancel_epi (L.map f)).mp e, fun a => ⟨inv (L.map f) ≫ a, by
      change L.map f ≫ _ = _
      simp⟩⟩

def pre {X Y : SimSpec.{u}} (f : X ⟶ Y) (Z : SimSpec.{u}) :=
  fun h : levelWeak.Q.obj Y ⟶ levelWeak.Q.obj Z => levelWeak.Q.map f ≫ h

theorem stableSquare {A B C D : SimSpec.{u}} {f : A ⟶ B} {g : C ⟶ D}
    {i : A ⟶ C} {j : B ⟶ D} (e : f ≫ j = i ≫ g)
    (hi : stable i) (hj : stable j) : stable f ↔ stable g := by
  have aux (Z) (hz : omega Z) : Function.Bijective (pre f Z) ↔
      Function.Bijective (pre g Z) := by
    have s : pre f Z ∘ pre j Z = pre i Z ∘ pre g Z := by
      funext h
      simp only [Function.comp_apply, pre, ← Category.assoc, ← Functor.map_comp, e]
    rw [← Function.Bijective.of_comp_iff (pre f Z) (show Function.Bijective (pre j Z) from hj Z hz),
      s, Function.Bijective.of_comp_iff' (show Function.Bijective (pre i Z) from hi Z hz)]
  exact ⟨fun h Z hz => (aux Z hz).mp (h Z hz), fun h Z hz => (aux Z hz).mpr (h Z hz)⟩

open StableTests.Tower

theorem towerW {A B : Sp.{u}} (f : A ⟶ B) : W f ↔ W (Q.map f) := by
  let aux (j : ℤ) :=
    restriction ⋙ Sequential.stableGroupFunctor.{u} j
  have e (j : ℤ) : IsIso ((aux j).map f) ↔ IsIso ((aux j).map (Q.map f)) := by
    have : IsIso ((aux j).map (η.app A)) := StableTests.Tower.stable A j
    have : IsIso ((aux j).map (η.app B)) := StableTests.Tower.stable B j
    rw [← isIso_comp_right_iff _ ((aux j).map (η.app B)),
        ← isIso_comp_left_iff ((aux j).map (η.app A)) ((aux j).map (Q.map f)),
        ← Functor.map_comp, ← Functor.map_comp, ← η.naturality]
    rfl
  exact ⟨fun h j => (e j).mp (h j),fun h j => (e j).mpr (h j)⟩

theorem createsOnOmega {A B : Sp.{u}} (f : A ⟶ B)
    (ha : Sequential.isOmegaSpectrum (restriction.obj A))
    (hb : Sequential.isOmegaSpectrum (restriction.obj B))
    (sa : omega (singular A)) (sb : omega (singular B)) :
    W f ↔ PermutationSpec.stable (U.map f) :=
  (omegaStableEquivalence_iff_levelWeakEquivalence (restriction.map f) ha hb).trans
    ((createsLevel f).trans (stableOmega (U.map f) sa sb).symm)

/-- MMSS 10.2 reduced to the singular images of the specific telescope
objects and their units. -/
theorem createsOfTower
    (ho : ∀ X : Sp.{u}, omega (singular (Q.obj X)))
    (hu : ∀ X : Sp.{u}, PermutationSpec.stable (U.map (η.app X)))
    {A B : Sp.{u}} (f : A ⟶ B) : W f ↔ PermutationSpec.stable (U.map f) := by
  have e : U.map f ≫ U.map (η.app B) = U.map (η.app A) ≫ U.map (Q.map f) := by
    rw [← U.map_comp, ← U.map_comp, ← η.naturality]
    rfl
  exact (towerW f).trans ((createsOnOmega (Q.map f) (isOmega A) (isOmega B)
    (ho A) (ho B)).trans (stableSquare e (hu A) (hu B)).symm)


open Opposite Convexity MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial unitInterval OnePoint
open JointGeometry.CWReplacement.Specs
open private realizationLift realizationLift_chart realizationChart realizationChart_continuous_iff
  standardProductHomeomorph standardProductHomeomorph_apply standardProductMap
  standardSimplex_chart realizationChart_naturality from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

def edgeHomeo : D (op ⦋1⦌) ≃ₜ I :=
  TopCat.stdSimplexHomeomorphI.{0}.trans Homeomorph.ulift

lemma time_eq {q : Deg} (s : Edge q) (t : D q) :
    time s t = edgeHomeo (t.map (SSet.stdSimplex.objEquiv s)) := by
  have h := standardSimplex_chart s t
  unfold time SSet.stdSimplex.toSSetObjI
  rw [Adjunction.homEquiv_unit]
  change edgeHomeo (SimplexCategory.toTopHomeo ⦋1⦌
    ((show SimplexCategory.toTop.{0}.obj q.unop ⟶ SSet.toTop.obj (Δ[1] : SSet.{0}) from ((sSetTopAdj.unit.app (Δ[1] : SSet.{0})).app q s).down) ⟨t⟩)) = _
  rw [sSetTopAdj_unit_app_app_down]
  exact congrArg edgeHomeo h

abbrev prism (p : Deg) : SSet.{0} := SSet.stdSimplex.obj p.unop ⊗ Δ[1]

def prismHomeo (p : Deg) : SSet.toTop.obj (prism p) ≃ₜ D p × I :=
  (standardProductHomeomorph p.unop.len 1).trans
    ((Homeomorph.refl _).prodCongr edgeHomeo)

lemma prism_chart {p q : Deg} (f : p ⟶ q) (s : Edge q) (t : D q) :
    prismHomeo p (realizationChart (X := prism p)
      (SSet.stdSimplex.objEquiv.symm f.unop,s) t) = (t.map f.unop,time s t) := by
  unfold prismHomeo
  rw [Homeomorph.trans_apply, standardProductHomeomorph_apply, time_eq]
  unfold standardProductMap
  erw [realizationChart_naturality, realizationChart_naturality,
    standardSimplex_chart, standardSimplex_chart]
  rfl

@[simp] lemma edge_zero : edgeHomeo (StdSimplex.single 0) = 0 :=
  congrArg ULift.down TopCat.stdSimplexHomeomorphI_vertex_zero.{0}
@[simp] lemma edge_one : edgeHomeo (StdSimplex.single 1) = 1 :=
  congrArg ULift.down TopCat.stdSimplexHomeomorphI_vertex_one.{0}
variable {Y : BasedSpace.{u}} {p : Deg}

def sample (x : (sing (loops Y)).obj p) : LoopSimplex (singularLevel Y) p where
  eval q f s := pack (A := Y) ⟨fun t =>
    asPath (ev (A := loops Y) x (t.map f.unop)) (time s t), by
      have h := Path.continuous_uncurry_iff.mpr
        (show Continuous (fun z => asPath (ev (A := loops Y) x z)) from
          (ev (A := loops Y) x).continuous)
      exact h.comp ((show Continuous (fun t : D q => t.map f.unop) by fun_prop).prodMk
        (time s).continuous)⟩
  ends := by
    intro q f i
    apply (TopCat.toSSetObjEquiv (TopCat.of Y) q).injective
    ext t
    change asPath (ev (A := loops Y) x (t.map f.unop)) (time _ t) = Y.point
    rw [time_eq]
    change asPath _ (edgeHomeo (t.map (fun _ => i))) = _
    rw [StdSimplex.map_const]
    fin_cases i
    · change asPath _ (edgeHomeo (StdSimplex.single 0)) = _
      rw [edge_zero, Path.source]
    · change asPath _ (edgeHomeo (StdSimplex.single 1)) = _
      rw [edge_one, Path.target]
  nat := by
    intro q r g f s
    apply (TopCat.toSSetObjEquiv (TopCat.of Y) r).injective
    ext t
    change asPath (ev (A := loops Y) x ((t.map g.unop).map f.unop)) (time s (t.map g.unop)) =
      asPath (ev (A := loops Y) x (t.map (f ≫ g).unop)) (time ((Δ[1] : SSet.{0}).map g s) t)
    rw [time_eq, time_eq, StdSimplex.map_map, StdSimplex.map_map]
    rfl

def prismValue (x : LoopSimplex (singularLevel Y) p) {n : SimplexCategory}
    (a : (prism p).obj (op n)) : C(D (op n),Y) :=
  ev (A := Y) (x.eval (op n) (SSet.stdSimplex.objEquiv a.1).op a.2)

lemma prismNat (x : LoopSimplex (singularLevel Y) p) {n m : SimplexCategory}
    (a : m ⟶ n) (z : (prism p).obj (op n)) (t : D (op m)) :
    prismValue x ((prism p).map a.op z) t = prismValue x z (t.map a) :=
  congrArg (fun k => ev (A := Y) k t)
    (x.nat a.op (SSet.stdSimplex.objEquiv z.1).op z.2).symm

def interpolate (x : LoopSimplex (singularLevel Y) p) : C(D p × I,Y) :=
  let g := realizationLift (prism p) (fun z t => prismValue x z t) (prismNat x)
  have hg : Continuous g := by
    apply (realizationChart_continuous_iff _ _).mpr
    intro n z
    exact (prismValue x z).continuous.congr fun t => (realizationLift_chart (fun z t => prismValue x z t) (prismNat x) z t).symm
  ⟨_,hg.comp (prismHomeo p).symm.continuous⟩

lemma interpolate_eval (x : LoopSimplex (singularLevel Y) p) {q : Deg}
    (f : p ⟶ q) (s : Edge q) (t : D q) :
    interpolate x (t.map f.unop,time s t) = ev (A := Y) (x.eval q f s) t := by
  rw [← prism_chart f s t]
  unfold interpolate
  simp only [ContinuousMap.coe_mk, Function.comp_apply, Homeomorph.symm_apply_apply]
  erw [realizationLift_chart]
  rfl

open private exists_shuffleChart shuffleSimplexLabel from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

lemma prismCover (z : D p × I) : ∃ (q : Deg) (f : p ⟶ q) (s : Edge q) (t : D q),
    (t.map f.unop,time s t) = z := by
  obtain ⟨a, rfl⟩ := (prismHomeo p).surjective z
  obtain ⟨b,t,rfl⟩ := exists_shuffleChart p.unop.len 1 a
  let z := shuffleSimplexLabel.{0} b
  exact ⟨_, (SSet.stdSimplex.objEquiv z.1).op, z.2, t,
    (prism_chart (p := p) (SSet.stdSimplex.objEquiv z.1).op z.2 t).symm⟩


lemma interpolate_end (x : LoopSimplex (singularLevel Y) p) (t : D p) (i : Fin 2) :
    interpolate x (t,edgeHomeo (StdSimplex.single i)) = Y.point := by
  let s : Edge p := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const p.unop ⦋1⦌ i)
  have h := interpolate_eval x (𝟙 p) s t
  rw [time_eq, show t.map (𝟙 p).unop = t from StdSimplex.map_id t,
    show t.map (SSet.stdSimplex.objEquiv s) = StdSimplex.single i from
      StdSimplex.map_const t i] at h
  exact h.trans (congrArg (fun k => ev (A := Y) k t) (x.ends p (𝟙 p) i))

def unsample (x : LoopSimplex (singularLevel Y) p) : (sing (loops Y)).obj p :=
  pack (A := loops Y) ⟨fun t => ⟨(interpolate x).curry t, by simpa using interpolate_end x t 0,
    by simpa using interpolate_end x t 1⟩, continuous_induced_rng.mpr (interpolate x).curry.continuous⟩

def loopEquiv (Y : BasedSpace.{u}) (p : Deg) :
    (sing (loops Y)).obj p ≃ LoopSimplex (singularLevel Y) p where
  toFun := sample
  invFun := unsample
  left_inv x := by
    apply (TopCat.toSSetObjEquiv (TopCat.of (loops Y)) p).injective
    ext t : 1
    apply loop_ext
    intro s
    have h (z : D p × I) : interpolate (sample (Y := Y) x) z =
        asPath (ev (A := loops Y) x z.1) z.2 := by
      obtain ⟨q,f,r,t,rfl⟩ := prismCover z
      exact interpolate_eval _ f r t
    exact h (t,s)
  right_inv x := by
    have h : (sample (unsample x)).eval = x.eval := by
      funext q f s
      apply (TopCat.toSSetObjEquiv (TopCat.of Y) q).injective
      ext t
      exact interpolate_eval x f s t
    exact (show ∀ a b : LoopSimplex (singularLevel Y) p, a.eval = b.eval → a = b by
      rintro ⟨a,_,_⟩ ⟨b,_,_⟩ h
      cases h
      rfl) _ _ h

theorem singularOmega (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    (A : Sp.{u}) (h : Sequential.isOmegaSpectrum (restriction.obj A)) :
    omega (singular A) := by
  refine ⟨kan A, fun n => ?_⟩
  let a := TopCat.ofHom (adjoint ((restrict A).obj.structureMap n)).hom
  refine ⟨sing (loops (A.val.level (n+1))), loopEquiv _, TopCat.toSSet.map a,
    (singularWeak a).mpr (h n), ?_, ?_⟩
  · intro p q f x r g s
    apply (TopCat.toSSetObjEquiv (TopCat.of (A.val.level (n+1))) r).injective
    ext t
    change asPath (ev (A := loops (A.val.level (n+1))) x ((t.map g.unop).map f.unop))
      (time s t) = _
    rw [StdSimplex.map_map]
    rfl
  · intro p x q f s
    rfl

namespace Realize
open KTheoryFoundations.Topology
open private realizationChart_map realizationChart_zero from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

def space (B : Based.{u}) : BasedSpace.{u} :=
  based (SSet.toTop.obj B.obj) (vertex (B.pt (op ⦋0⦌)))

lemma chart_pt (B : Based.{u}) (q : Deg) (t : D q) :
    realizationChart (B.pt q) t = (space B).point := by
  let f := SimplexCategory.const q.unop ⦋0⦌ 0
  rw [← B.nat f.op, realizationChart_map, realizationChart_zero]
  rfl

def liftSimplex (B : Based.{u}) {q : Deg} (x : B.obj.obj q) :
    (sing (space B)).obj q := pack (A := space B) (realizationChart x)

lemma lift_nat (B : Based.{u}) {q r : Deg} (f : q ⟶ r) (x : B.obj.obj q) :
    (sing (space B)).map f (liftSimplex B x) = liftSimplex B (B.obj.map f x) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (space B)) r).injective
  ext t
  exact (realizationChart_map f.unop x t).symm

lemma step_nat {q r : Deg} (f : q ⟶ r) (s : Edge q) (n : ℕ) :
    pull f (⟨_,.susp s⟩ : Arrow q n (n+1)) =
      ⟨_,.susp ((Δ[1] : SSet.{0}).map f s)⟩ := by
  apply Subtype.ext
  ext t : 1
  change circle n (time s (t.map f.unop)) = circle n (time _ t)
  rw [time_eq, time_eq, StdSimplex.map_map]
  rfl

lemma step_end (q : Deg) (i : Fin 2) (n : ℕ) :
    (⟨_,.susp (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ i))⟩ :
      Arrow q n (n+1)) = ⟨_,.zero⟩ := by
  apply Subtype.ext
  ext t : 1
  change circle n (time _ t) = ∞
  rw [time_eq]
  change circle n (edgeHomeo (t.map (fun _ => i))) = _
  rw [StdSimplex.map_const]
  fin_cases i
  · exact (show circle n (edgeHomeo (StdSimplex.single 0)) = ∞ by rw [edge_zero]; simp [circle])
  · exact (show circle n (edgeHomeo (StdSimplex.single 1)) = ∞ by rw [edge_one]; norm_num [circle])

variable (X : SimSpec.{u}) (n : ℕ)

def loopLabel {q : Deg} (x : (X.level n).obj.obj q) :
    LoopSimplex (singularLevel (space (X.level (n+1)))) q where
  eval r f s := liftSimplex _ (X.act ⟨_,.susp s⟩ ((X.level n).obj.map f x))
  ends := by
    intro r f i
    rw [step_end, X.zero]
    apply (TopCat.toSSetObjEquiv (TopCat.of (space (X.level (n+1)))) r).injective
    ext t
    exact chart_pt _ _ _
  nat := by
    intro r p g f s
    change (sing _).map g (liftSimplex _ _) = _
    rw [lift_nat, X.nat, step_nat, Functor.map_comp]
    rfl

def loopChart {q : Deg} (x : (X.level n).obj.obj q) :
    C(D q, loops (space (X.level (n+1)))) :=
  ev (A := loops (space (X.level (n+1)))) (unsample (loopLabel X n x))

lemma loopChart_nat {a b : SimplexCategory} (f : a ⟶ b)
    (x : (X.level n).obj.obj (op b)) (t : D (op a)) :
    loopChart X n ((X.level n).obj.map f.op x) t = loopChart X n x (t.map f) := by
  apply loop_ext
  intro s
  have aux (z : D (op a) × I) :
      interpolate (loopLabel X n ((X.level n).obj.map f.op x)) z =
      interpolate (loopLabel X n x) (z.1.map f,z.2) := by
    obtain ⟨q,g,e,u,rfl⟩ := prismCover z
    dsimp only
    rw [interpolate_eval, StdSimplex.map_map]
    refine Eq.trans ?_ (interpolate_eval (loopLabel X n x) (f.op ≫ g) e u).symm
    simp only [loopLabel,Functor.map_comp, ConcreteCategory.comp_apply]
  exact aux (t,s)

def loopStructure : C(space (X.level n),loops (space (X.level (n+1)))) :=
  let g := realizationLift (X.level n).obj (fun z t => loopChart X n z t) (loopChart_nat X n)
  have hg : Continuous g := by
    apply (realizationChart_continuous_iff _ _).mpr
    intro a z
    exact (loopChart X n z).continuous.congr fun t =>
      (realizationLift_chart (fun z t => loopChart X n z t) (loopChart_nat X n) z t).symm
  ⟨g,hg⟩

lemma structure_chart {q : Deg} (x : (X.level n).obj.obj q) (t : D q) :
    loopStructure X n (realizationChart x t) = loopChart X n x t :=
  realizationLift_chart (fun z t => loopChart X n z t) (loopChart_nat X n) x t

lemma structure_eval {q : Deg} (x : (X.level n).obj.obj q) (t : D q) (s : Edge q) :
    asPath (loopStructure X n (realizationChart x t)) (time s t) =
      realizationChart (X.act ⟨_,.susp s⟩ x) t := by
  rw [structure_chart]
  have h := interpolate_eval (loopLabel X n x) (𝟙 q) s t
  rw [show t.map (𝟙 q).unop = t from StdSimplex.map_id t] at h
  change _ = realizationChart (X.act ⟨_,.susp s⟩ ((X.level n).obj.map (𝟙 q) x)) t at h
  erw [(X.level n).obj.map_id] at h
  exact h

lemma cover (x : space (X.level n)) (s : I) :
    ∃ (q : Deg) (a : (X.level n).obj.obj q) (t : D q) (e : Edge q),
      realizationChart a t = x ∧ time e t = s := by
  obtain ⟨m,a,⟨t⟩,rfl⟩ := exists_simplexMap_eq (X.level n).obj x
  obtain ⟨q,f,e,u,h⟩ := prismCover (p := op m) (t,s)
  refine ⟨q,(X.level n).obj.map f a,u,e,?_,congrArg Prod.snd h⟩
  exact (realizationChart_map f.unop a u).trans (congrArg (realizationChart a) (congrArg Prod.fst h))

lemma loop_point (t : I) :
    asPath (loopStructure X n (space (X.level n)).point) t =
    (space (X.level (n+1))).point := by
  let q := op ⦋1⦌
  let s : Edge q := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let u := edgeHomeo.symm t
  have e : time s u = t := by
    rw [time_eq, show u.map (SSet.stdSimplex.objEquiv s) = u from StdSimplex.map_id u]
    exact edgeHomeo.apply_symm_apply _
  rw [← chart_pt (X.level n) q u, ← e, structure_eval, X.base, chart_pt]

def structureMap : BasedMap (suspension (space (X.level n))) (space (X.level (n+1))) :=
  suspDesc ⟨fun p => asPath (loopStructure X n p.2) p.1,
    (Path.continuous_uncurry_iff.mpr
      (show Continuous (fun z => asPath (loopStructure X n z)) from
        (loopStructure X n).continuous)).comp continuous_swap⟩ (by
    rintro ⟨t,x⟩ (ht | ht | hx)
    · change t = 0 at ht
      subst t
      exact (asPath (loopStructure X n x)).source
    · change t = 1 at ht
      subst t
      exact (asPath (loopStructure X n x)).target
    · change x = _ at hx
      subst x
      exact loop_point X n t)

open P202.Cellular JointTopology
def obj : Seq.{u} where
  obj := { stage := fun k => space (X.level k), structureMap := structureMap X }
  property := by
    intro k
    let B := SSet.toTop.obj (X.level k).obj
    let : CWStructure B := realizationCWStructure _
    let : T2Space B := CWStructure.hausdorff
    exact ⟨C1_6.cwGenerated B, (weakHausdorff_of_t2 : WeakHausdorff.{u} B)⟩

variable {X} {Z : SimSpec.{u}}
def levelMap (f : X ⟶ Z) (k : ℕ) : BasedMap (space (X.level k)) (space (Z.level k)) where
  hom := ((realizationAt k).map f).hom
  point_eq := by
    change realization.map _ (vertex _) = vertex _
    rw [vertexNaturality, (show Hom X Z from f).pt]

lemma level_chart (f : X ⟶ Z) (k : ℕ) {q : Deg} (x : (X.level k).obj.obj q) (t : D q) :
    levelMap f k (realizationChart x t) =
      realizationChart (((show Hom X Z from f).app k).app q x) t :=
  realizationChart_naturality _ _ _

def map (f : X ⟶ Z) : obj X ⟶ obj Z := ObjectProperty.homMk {
  level := levelMap f
  commute := by
    intro k s x
    change levelMap f (k+1) (asPath (loopStructure X k x) s) =
      asPath (loopStructure Z k (levelMap f k x)) s
    obtain ⟨q,a,t,e,rfl,rfl⟩ := cover X k x s
    erw [structure_eval, level_chart, level_chart, structure_eval, (show Hom X Z from f).nat] }

def R : SimSpec.{u} ⥤ Seq.{u} where
  obj := obj
  map := map
  map_id X := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n x
    exact ConcreteCategory.congr_hom ((realizationAt n).map_id X) x
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n x
    exact ConcreteCategory.congr_hom ((realizationAt n).map_comp f g) x

def counitLevel (Y : BasedSpace.{u}) : BasedMap (space (singularLevel Y)) Y :=
  ⟨(sSetTopAdj.counit.app Y.space).hom,
    KTheoryFoundations.Homotopy.SingularPathPullback.counit_vertex Y.space Y.point⟩

lemma counit_chart (Y : BasedSpace.{u}) {q : Deg} (x : (sing Y).obj q) (t : D q) :
    counitLevel Y (realizationChart x t) = ev (A := Y) x t := by
  have h := congrArg (fun f : sing Y ⟶ sing Y => (f.app q x).down)
    (sSetTopAdj.right_triangle_components Y.space)
  change ((sSetTopAdj.unit.app (sing Y)).app q x).down ≫
    sSetTopAdj.counit.app Y.space = x.down at h
  rw [sSetTopAdj_unit_app_app_down] at h
  exact ConcreteCategory.congr_hom h (ULift.up t)

def counit (A : Sp.{u}) : R.obj (U.obj A) ⟶ restriction.obj A :=
  ObjectProperty.homMk {
    level := fun k => counitLevel (A.val.level k)
    commute := by
      intro k s x
      change counitLevel (A.val.level (k+1))
        (asPath (loopStructure (singular A) k x) s) =
          A.val.act (circle k s) (counitLevel (A.val.level k) x)
      obtain ⟨q,a,t,e,rfl,rfl⟩ := cover (singular A) k x s
      erw [structure_eval, counit_chart, counit_chart]
      rfl }

theorem counit_natural {A B : Sp.{u}} (f : A ⟶ B) :
    R.map (U.map f) ≫ counit B = counit A ≫ restriction.map f := by
  apply ObjectProperty.hom_ext
  apply SpectrumMap.ext
  intro k x
  exact ConcreteCategory.congr_hom (Cellular.singularCounit.2
    (TopCat.ofHom ((show Map A B from f).level k).hom)) x

def groups (j : ℤ) := R.{u} ⋙ Sequential.stableGroupFunctor j

theorem groupsWeak (j : ℤ) : levelWeak.IsInvertedBy (groups.{u} j) := by
  intro X Z f hf
  exact JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
    (R.map f).hom hf j

theorem groupsSingular {A B : Sp.{u}} (f : A ⟶ B) (j : ℤ) :
    IsIso ((groups j).map (U.map f)) ↔
      IsIso ((Sequential.stableGroupFunctor j).map (restriction.map f)) := by
  let P := Sequential.stableGroupFunctor.{u} j
  have h (C : Sp.{u}) : IsIso (P.map (counit C)) :=
    JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
      (counit C).hom (fun k => (Cellular.singularCounit.1 (C.val.level k).space).2) j
  change IsIso (P.map (R.map (U.map f))) ↔ IsIso (P.map (restriction.map f))
  rw [← isIso_comp_right_iff _ (P.map (counit B)),
      ← isIso_comp_left_iff (P.map (counit A)) (P.map (restriction.map f)),
      ← P.map_comp, ← P.map_comp, counit_natural]

end Realize

open private firstIso precomp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableTests
open Realize

/-- Testing against the two singular telescope objects suffices for reflection.
Realized sequential stable groups are only used as invariants of the level
localization. -/
theorem reflects
    (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    {A B : Sp.{u}} (f : A ⟶ B) (hf : PermutationSpec.stable (U.map f)) : W f := by
  let L := levelWeak.{u}.Q
  have ho (X : Sp.{u}) : omega (U.obj (Q.obj X)) :=
    singularOmega kan _ (isOmega X)
  obtain ⟨g,hg⟩ := (hf _ (ho A)).2 (L.map (U.map (η.app A)))
  change L.map (U.map f) ≫ g = L.map (U.map (η.app A)) at hg
  have e : g ≫ L.map (U.map (Q.map f)) = L.map (U.map (η.app B)) := by
    apply (hf _ (ho B)).1
    change L.map (U.map f) ≫ _ = L.map (U.map f) ≫ _
    rw [← Category.assoc, hg, ← L.map_comp, ← L.map_comp, ← U.map_comp,
      ← U.map_comp, ← η.naturality]
    rfl
  intro j
  let F := Localization.lift (groups j) (groupsWeak j) L
  have unit (X : Sp.{u}) : IsIso (F.map (L.map (U.map (η.app X)))) :=
    (NatIso.isIso_map_iff (Localization.fac _ (groupsWeak j) L) _).mpr
      ((groupsSingular _ _).mpr (StableTests.Tower.stable X j))
  have : IsIso (F.map (L.map (U.map f)) ≫ F.map g) := by
    rw [← F.map_comp, hg]
    exact unit A
  have : IsIso (F.map g ≫ F.map (L.map (U.map (Q.map f)))) := by
    rw [← F.map_comp, e]
    exact unit B
  exact (groupsSingular f j).mp
    ((NatIso.isIso_map_iff (Localization.fac _ (groupsWeak j) L) _).mp
      (firstIso (F.map (L.map (U.map f))) (F.map g) (F.map (L.map (U.map (Q.map f))))))


namespace Telescope
open JointGeometry.CWReplacement
open private convenientTelescopeFunctor convenientTelescopeUnit from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement

abbrev T := convenientTelescopeFunctor.{u}
abbrev ι := convenientTelescopeUnit.{u}

theorem omegaT (X : Seq.{u}) : Sequential.isOmegaSpectrum (T.obj X) :=
  OmegaAdjoints.telescopeSpectrum_isOmega X

theorem unitW (X : Seq.{u}) : Sequential.stableEquivalences (ι.app X) :=
  telescopeUnit_stableEquivalence X

theorem mapWeak {X Y : Seq.{u}} (f : X ⟶ Y) (h : Sequential.stableEquivalences f) :
    LevelSpec.weak LevelSpec.seq (T.map f) := by
  apply (omegaStableEquivalence_iff_levelWeakEquivalence (T.map f) (omegaT _) (omegaT _)).mp
  intro j
  let P := Sequential.stableGroupFunctor.{u} j
  have : IsIso (P.map (ι.app X)) := unitW X j
  have : IsIso (P.map (ι.app Y)) := unitW Y j
  have : IsIso (P.map f) := h j
  change IsIso (P.map (T.map f))
  rw [← isIso_comp_left_iff (P.map (ι.app X)), ← P.map_comp, ← ι.naturality, P.map_comp]
  change IsIso (P.map f ≫ P.map (ι.app Y))
  infer_instance

def stage (X : SimSpec.{u}) (n : ℕ) : BasedSpace.{u} := (T.obj (R.obj X)).obj.stage n

def stageMap {X Y : SimSpec.{u}} (f : X ⟶ Y) (n : ℕ) :
    (sing (stage X n)) ⟶ (sing (stage Y n)) :=
  TopCat.toSSet.map (TopCat.ofHom ((T.map (R.map f)).hom.level n).hom)

def stageUnit (X : SimSpec.{u}) (n : ℕ) : (X.level n).obj ⟶ sing (stage X n) :=
  sSetTopAdj.unit.app _ ≫
    TopCat.toSSet.map (TopCat.ofHom (((ι.app (R.obj X)).hom.level n).hom))

theorem stageUnitWeak (X : SimSpec.{u}) (h : Sequential.isOmegaSpectrum (R.obj X)) (n : ℕ) :
    weak (stageUnit X n) := by
  have hw := (omegaStableEquivalence_iff_levelWeakEquivalence
    (ι.app (R.obj X)) h (omegaT _)).mp (unitW _) n
  have hu : weak (sSetTopAdj.unit.app (X.level n).obj) := by
    apply (HWeakLaws.twoOfThree _ _).2.1
      (Cellular.singularCounit.1 (SSet.toTop.obj (X.level n).obj)).2
    erw [← TopCat.hom_comp, sSetTopAdj.left_triangle_components]
    exact HWeakLaws.ofHomotopyInverse ⟨ContinuousMap.id _, .refl _, .refl _⟩
  unfold weak stageUnit
  rw [Functor.map_comp, TopCat.hom_comp]
  exact (HWeakLaws.twoOfThree _ _).1 hu ((singularWeak _).mpr hw)

/-- The action on the singular telescope must commute with both stagewise
maps and the inclusion of the bottom of the telescope. -/
structure Action where
  diagram : SimSpec.{u} ⥤ SimSpec.{u}
  unit : 𝟭 _ ⟶ diagram
  identify : ∀ X n, ((diagram.obj X).level n).obj ≅ sing (stage X n)
  maps : ∀ {X Y} (f : X ⟶ Y) n,
    (show Hom _ _ from diagram.map f).app n ≫ (identify Y n).hom =
      (identify X n).hom ≫ stageMap f n
  units : ∀ X n, (show Hom _ _ from unit.app X).app n ≫ (identify X n).hom =
    stageUnit X n

lemma weakIso {X Y : SSet.{u}} (e : X ≅ Y) : weak e.hom := by
  apply HWeakLaws.ofHomotopyInverse
  refine ⟨(SSet.toTop.map e.inv).hom,?_,?_⟩
  · rw [← TopCat.hom_comp, ← Functor.map_comp, e.hom_inv_id, SSet.toTop.map_id]
    exact .refl _
  · rw [← TopCat.hom_comp, ← Functor.map_comp, e.inv_hom_id, SSet.toTop.map_id]
    exact .refl _

lemma weakCancel {X Y Z : SSet.{u}} {f : X ⟶ Y} (e : Y ≅ Z)
    (h : weak (f ≫ e.hom)) : weak f := by
  unfold weak at h
  rw [Functor.map_comp, TopCat.hom_comp] at h
  exact (HWeakLaws.twoOfThree _ _).2.1 (weakIso e) h

theorem Action.mapsWeak (a : Action.{u}) {X Y : SimSpec.{u}} (f : X ⟶ Y)
    (h : Sequential.stableEquivalences (R.map f)) : levelWeak (a.diagram.map f) := by
  intro n
  apply weakCancel (a.identify Y n)
  rw [a.maps]
  unfold weak
  rw [Functor.map_comp, TopCat.hom_comp]
  exact (HWeakLaws.twoOfThree _ _).1 (weakIso _) ((singularWeak _).mpr (mapWeak _ h n))

theorem preserves (a : Action.{u})
    (hΩ : ∀ X : SimSpec.{u}, omega X → Sequential.isOmegaSpectrum (R.obj X))
    {X Y : SimSpec.{u}} (f : X ⟶ Y) (hf : Sequential.stableEquivalences (R.map f)) :
    PermutationSpec.stable f := by
  let L := levelWeak.{u}.Q
  have h : levelWeak.IsInvertedBy (a.diagram ⋙ L) := by
    intro A B g hg
    exact levelWeak.Q_inverts _ (a.mapsWeak g (fun j => groupsWeak j g hg))
  let D := Localization.lift (a.diagram ⋙ L) h L
  let τ : L ⟶ a.diagram ⋙ L := Functor.whiskerRight a.unit L
  let α := Localization.liftNatTrans L levelWeak L (a.diagram ⋙ L) (𝟭 _) D τ
  have : IsIso (D.map (L.map f)) :=
    (NatIso.isIso_map_iff (Localization.fac _ h L) f).mpr
      (levelWeak.Q_inverts _ (a.mapsWeak f hf))
  intro Z hz
  have hw : levelWeak (a.unit.app Z) := by
    intro n
    apply weakCancel (a.identify Z n)
    rw [a.units]
    exact stageUnitWeak Z (hΩ Z hz) n
  have : IsIso (α.app (L.obj Z)) := by
    have : IsIso (τ.app Z) := levelWeak.Q_inverts _ hw
    unfold α
    rw [Localization.liftNatTrans_app]
    infer_instance
  exact precomp α (L.map f) (Z := L.obj Z)

theorem createsOfAction (a : Action.{u})
    (hΩ : ∀ X : SimSpec.{u}, omega X → Sequential.isOmegaSpectrum (R.obj X))
    (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    {A B : Sp.{u}} (f : A ⟶ B) : W f ↔ PermutationSpec.stable (U.map f) :=
  ⟨fun h => preserves a hΩ _ (fun j => (groupsSingular f j).mpr (h j)),
    reflects kan f⟩

end Telescope

/-- The space-level comparison needed for preservation. The formula specifies
the map on every simplex of the prism and so determines it uniquely. -/
def LoopComparison : Prop :=
  ∀ (B : Based.{u}), SSet.KanComplex B.obj →
  ∀ (L : SSet.{u}) (e : ∀ q, L.obj q ≃ LoopSimplex B q),
    (∀ p q (f : p ⟶ q) x r g s, (e q (L.map f x)).eval r g s =
      (e p x).eval r (f ≫ g) s) →
    ∃ c : C(SSet.toTop.obj L, loops (space B)), HPi.Spec.weakEquivalence c ∧
      ∀ q (x : L.obj q) (t : D q) (s : Edge q),
        asPath (c (realizationChart x t)) (time s t) =
          realizationChart ((e q x).eval q (𝟙 q) s) t

theorem omegaRealization (hc : LoopComparison.{u}) (X : SimSpec.{u}) (hx : omega X) :
    Sequential.isOmegaSpectrum (R.obj X) := by
  intro n
  obtain ⟨L,e,a,ha,hn,he⟩ := hx.2 n
  obtain ⟨c,hw,hc⟩ := hc _ (hx.1 (n+1)) L e hn
  have eq : (adjoint ((R.obj X).obj.structureMap n)).hom =
      c.comp (SSet.toTop.map a).hom := by
    ext x : 1
    apply loop_ext
    intro s
    change asPath (loopStructure X n x) s = asPath (c (SSet.toTop.map a x)) s
    obtain ⟨q,b,t,r,rfl,rfl⟩ := cover X n x s
    erw [structure_eval, realizationChart_naturality, hc, he, (X.level n).obj.map_id]
    rfl
  rw [eq]
  exact (HWeakLaws.twoOfThree _ _).1 ha hw


namespace ParameterAction
open KTheoryFoundations.Topology
open private productInverse productInverse_chart productChart_continuous
  productInverse_projection productProjection_chart realizationChart_map from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {p q r : Deg} {a b c : ℕ}
abbrev simplex (p : Deg) := SSet.stdSimplex.{u}.obj p.unop

def joint (B : Based.{u}) (p : Deg) (t : D p) (x : space B) :
    realization.obj (B.obj ⊗ simplex.{u} p) :=
  productInverse (X := B.obj) (Y := simplex.{u} p)
    (x,(SimplexCategory.toTopHomeo _).symm t)

lemma jointChart (B : Based.{u}) (f : p ⟶ q) (t : D q) (x : B.obj.obj q) :
    joint B p (t.map f.unop) (realizationChart x t) =
      realizationChart (X := B.obj ⊗ simplex.{u} p)
        (x,SSet.stdSimplex.objEquiv.symm f.unop) t := by
  let y : (simplex.{u} p).obj q := SSet.stdSimplex.objEquiv.symm f.unop
  have e : (SimplexCategory.toTopHomeo.{u} p.unop).symm (t.map f.unop) =
      realizationChart y t := (Homeomorph.symm_apply_eq _).mpr (standardSimplex_chart y t).symm
  unfold joint
  rw [e]
  have h := productInverse_projection B.obj (simplex.{u} p)
    (realizationChart (X := B.obj ⊗ simplex.{u} p) (x,y) t)
  change productInverse (realization.map (fst _ _) _,realization.map (snd _ _) _) = _ at h
  erw [realizationChart_naturality, realizationChart_naturality] at h
  exact h

lemma jointCover (B : Based.{u}) (t : D p) (x : space B) :
    ∃ (q : Deg) (f : p ⟶ q) (u : D q) (y : B.obj.obj q),
      u.map f.unop = t ∧ realizationChart y u = x := by
  obtain ⟨e,he⟩ := realizationProduct B.obj (simplex.{u} p)
  let z := e.inv (x,(SimplexCategory.toTopHomeo _).symm t)
  have h := he z
  unfold z at h
  erw [← TopCat.comp_app, e.inv_hom_id] at h
  change (x,(SimplexCategory.toTopHomeo _).symm t) =
    (realization.map (fst B.obj (simplex.{u} p)) z, realization.map (snd _ _) z) at h
  obtain ⟨m,⟨y,w⟩,⟨u⟩,hz⟩ := exists_simplexMap_eq _ z
  change realizationChart (X := B.obj ⊗ simplex.{u} p) (y,w) u = z at hz
  erw [← hz, realizationChart_naturality, realizationChart_naturality] at h
  refine ⟨op m,(SSet.stdSimplex.objEquiv w).op,u,y,?_,(congrArg Prod.fst h).symm⟩
  exact (standardSimplex_chart w u).symm.trans
    ((Homeomorph.symm_apply_eq _).mp (congrArg Prod.snd h)).symm

lemma jointCont (B : Based.{u}) (p : Deg) :
    Continuous (fun z : D p × space B => joint B p z.1 z.2) := by
  let y := SSet.yonedaEquiv (𝟙 (simplex.{u} p))
  have e (t : D p) : (SimplexCategory.toTopHomeo.{u} p.unop).symm t =
      realizationChart y t := by
    apply (Homeomorph.symm_apply_eq _).mpr
    erw [standardSimplex_chart, SSet.stdSimplex.objEquiv_yonedaEquiv_id]
    exact (StdSimplex.map_id t).symm
  have h {m : SimplexCategory} (x : B.obj.obj (op m)) :
      Continuous (fun z : D (op m) × D p => joint B p z.2 (realizationChart x z.1)) := by
    simpa only [joint,e,productInverse_chart] using productChart_continuous x y
  have h' (x : space B) : Continuous (fun t => joint B p t x) := by
    obtain ⟨m,a,⟨t⟩,rfl⟩ := exists_simplexMap_eq B.obj x
    exact (h a).comp (continuous_const.prodMk continuous_id)
  let F := fun x : space B => (⟨_,h' x⟩ : C(D p, realization.obj (B.obj ⊗ simplex.{u} p)))
  have hF : Continuous F := (realizationChart_continuous_iff B.obj F).mpr
    (fun m a => ContinuousMap.continuous_of_continuous_uncurry _ (h a))
  let : T2Space (D p) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨F,hF⟩).comp continuous_swap

variable (X : SimSpec.{u})

def actMap (i : Arrow p a b) : (X.level a).obj ⊗ simplex.{u} p ⟶ (X.level b).obj where
  app q := TypeCat.ofHom (fun z => X.act (pull (SSet.stdSimplex.objEquiv z.2).op i) z.1)
  naturality q r g := by
    apply ConcreteCategory.hom_ext
    intro z
    change _ = (X.level b).obj.map g (X.act (pull (SSet.stdSimplex.objEquiv z.2).op i) z.1)
    rw [X.nat]
    change X.act (pull ((SSet.stdSimplex.objEquiv z.2).op ≫ g) i) ((X.level a).obj.map g z.1) = _
    apply congrArg (fun k : Arrow r a b => X.act k ((X.level a).obj.map g z.1))
    apply Subtype.ext
    ext t : 1
    change i.val _ = i.val ((t.map g.unop).map (SSet.stdSimplex.objEquiv z.2))
    rw [StdSimplex.map_map]
    rfl

def act (i : Arrow p a b) (t : D p) (x : space (X.level a)) : space (X.level b) :=
  realization.map (actMap X i) (joint _ p t x)

lemma actCont (i : Arrow p a b) :
    Continuous (fun z : D p × space (X.level a) => act X i z.1 z.2) :=
  (realization.map (actMap X i)).hom.continuous.comp (jointCont _ _)

lemma actChart (i : Arrow p a b) (f : p ⟶ q) (t : D q) (x : (X.level a).obj.obj q) :
    act X i (t.map f.unop) (realizationChart x t) =
      realizationChart (X.act (pull f i) x) t := by
  unfold act
  erw [jointChart, realizationChart_naturality]
  rfl

lemma pullId (i : Arrow p a b) : pull (𝟙 p) i = i := by
  apply Subtype.ext
  ext t : 1
  exact congrArg i.val (StdSimplex.map_id t)

lemma actSelf (i : Arrow p a b) (t : D p) (x : (X.level a).obj.obj p) :
    act X i t (realizationChart x t) = realizationChart (X.act i x) t := by
  have h := actChart X i (𝟙 p) t x
  rwa [pullId, show t.map (𝟙 p).unop = t from StdSimplex.map_id t] at h

lemma actPull (i : Arrow p a b) (f : p ⟶ q) (t : D q) (x : space (X.level a)) :
    act X (pull f i) t x = act X i (t.map f.unop) x := by
  obtain ⟨r,g,u,y,rfl,rfl⟩ := jointCover _ t x
  have h : pull g (pull f i) = pull (f ≫ g) i := by
    apply Subtype.ext
    ext v : 1
    exact congrArg i.val (StdSimplex.map_map v g.unop f.unop)
  rw [actChart, h, StdSimplex.map_map]
  exact (actChart X i (f ≫ g) u y).symm

lemma actBase (i : Arrow p a b) (t : D p) :
    act X i t (space (X.level a)).point = (space (X.level b)).point := by
  rw [← chart_pt _ p t, actSelf, X.base, chart_pt]

lemma actZero (t : D p) (x : space (X.level a)) :
    act X (⟨_,.zero⟩ : Arrow p a b) t x = (space (X.level b)).point := by
  obtain ⟨q,f,u,y,rfl,rfl⟩ := jointCover _ t x
  rw [actChart]
  exact (congrArg (fun z => realizationChart z u) (X.zero (n := b) y)).trans (chart_pt _ _ _)

lemma actIdent (t : D p) (x : space (X.level a)) :
    act X (⟨_,.identArrow⟩ : Arrow p a a) t x = x := by
  obtain ⟨q,f,u,y,rfl,rfl⟩ := jointCover _ t x
  rw [actChart]
  exact congrArg (fun z => realizationChart z u) (X.ident y)

lemma actComp (i : Arrow p a b) (j : Arrow p b c) (k : Arrow p a c)
    (h : ∀ t, k.val t = compose (j.val t) (i.val t)) (t : D p) (x : space (X.level a)) :
    act X k t x = act X j t (act X i t x) := by
  obtain ⟨q,f,u,y,rfl,rfl⟩ := jointCover _ t x
  rw [actChart,actChart,actChart]
  exact congrArg (fun z => realizationChart z u)
    (X.comp _ _ _ (fun v => h (v.map f.unop)) y)

lemma actNatural {Y : SimSpec.{u}} (g : X ⟶ Y) (i : Arrow p a b) (t : D p)
    (x : space (X.level a)) :
    levelMap g b (act X i t x) = act Y i t (levelMap g a x) := by
  obtain ⟨q,f,u,y,rfl,rfl⟩ := jointCover _ t x
  erw [actChart,level_chart,level_chart,actChart,(show Hom X Y from g).nat]

def rotLin (a : ℕ) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate (a+1))
def unrot (a : ℕ) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate (a+1)).symm

lemma rotFirst (x : V (a+1)) : (split a 1 ((unrot a) x)).ofLp.1 = drop x := by
  ext i
  change x (finRotate (a+1) ⟨i.val,i.isLt.trans_le a.le_succ⟩) = x i.succ
  rw [finRotate_of_lt i.isLt]
  rfl

lemma rotLast (x : V (a+1)) : (split a 1 ((unrot a) x)).ofLp.2 0 = x 0 := by
  change x (finRotate (a+1) (Fin.last a)) = x 0
  rw [finRotate_last]

lemma rotSplit (x : V a) (y : V 1) (z : V (a+1))
    (hz : drop z = x) (hy : z 0 = y 0) :
    rotLin a ((split a 1).symm (WithLp.toLp 2 (x,y))) = z := by
  apply (rotLin a).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  rw [show (rotLin a).symm = unrot a from LinearIsometryEquiv.piLpCongrLeft_symm _]
  apply (split a 1).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact (rotFirst z).trans hz |>.symm
  · ext i
    rw [Subsingleton.elim i 0]
    exact ((rotLast z).trans hy).symm

lemma shiftFormula (j : J a b) : shift j =
    compose (permutation (finRotate (b+1)))
      (compose (directSum j (unit 1)) (permutation (finRotate (a+1)).symm)) := by
  cases j using OnePoint.rec with
  | infty => rfl
  | coe z =>
    symm
    apply total_ext
    · intro x
      change rotLin b ((split b 1).symm (WithLp.toLp 2
        (z.emb (split a 1 ((unrot a) x)).ofLp.1,
          (split a 1 ((unrot a) x)).ofLp.2))) = liftEmb z.emb x
      apply rotSplit
      · rw [drop_lift,rotFirst]
      · exact (rotLast x).symm
    · simp only [map_zero, add_zero, zero_add]
      exact rotSplit z.vec 0 (inclusion b z.vec) (drop_inc _) (inc_zero _)

def up (i : Arrow p a b) : Arrow p (a+1) (b+1) := by
  let j : Arrow p (a+1) (b+1) := ⟨_,.sum i.property (.identArrow (n := 1))
    (Enriched.dsC.comp (i.val.continuous.prodMk continuous_const))⟩
  let k : Arrow p (a+1) (b+1) := ⟨_,.comp (.perm (finRotate (a+1)).symm) j.property
    (Enriched.compC.comp (j.val.continuous.prodMk continuous_const))⟩
  refine ⟨⟨_,shift_continuous.comp i.val.continuous⟩,?_⟩
  have h := Generated.comp k.property (.perm (finRotate (b+1)))
    (Enriched.compC.comp (continuous_const.prodMk k.val.continuous))
  convert h using 1
  ext t : 1
  exact shiftFormula (i.val t)

lemma upVal (i : Arrow p a b) (t : D p) : (up i).val t = shift (i.val t) := rfl

lemma actCircle (s : Edge p) (t : D p) (x : space (X.level a)) :
    act X (⟨_, .susp s⟩ : Arrow p a (a+1)) t x =
      asPath (loopStructure X a x) (time s t) := by
  obtain ⟨q,f,u,y,rfl,rfl⟩ := jointCover _ t x
  have h : time s (u.map f.unop) = time ((Δ[1] : SSet.{0}).map f s) u := by
    rw [time_eq,time_eq,StdSimplex.map_map]
    rfl
  rw [actChart,step_nat,h,structure_eval]

def composite (i : Arrow p a b) (j : Arrow p b c) : Arrow p a c :=
  ⟨_,.comp i.property j.property
    (Enriched.compC.comp (j.val.continuous.prodMk i.val.continuous))⟩

lemma circleSquare (i : Arrow p a b) (t : D p) (s : I) (x : space (X.level a)) :
    act X (up i) t (asPath (loopStructure X a x) s) =
      asPath (loopStructure X b (act X i t x)) s := by
  obtain ⟨q,f,e,u,h⟩ := prismCover (p := p) (t,s)
  have ht : u.map f.unop = t := congrArg Prod.fst h
  have hs : time e u = s := congrArg Prod.snd h
  rw [← ht, ← hs, ← actPull, ← actPull, ← actCircle, ← actCircle]
  let j := (⟨_,.susp e⟩ : Arrow q a (a+1))
  let k := composite j (pull f (up i))
  rw [← actComp X j (pull f (up i)) k (fun _ => rfl)]
  apply actComp
  intro v
  exact shift_circle (i.val (v.map f.unop)) (time e v)

open JointGeometry.CWReplacement
open Topology
abbrev layer (n k : ℕ) := towerStages (R.obj X).obj n k
abbrev trans (n k : ℕ) := towerStep (R.obj X).obj n k

def onLayer : (k : ℕ) → {a b : ℕ} → Arrow p a b → D p →
    BasedMap (layer X a k) (layer X b k) :=
  Nat.rec (motive := fun k => {a b : ℕ} → Arrow p a b → D p → BasedMap (layer X a k) (layer X b k))
    (fun {_ _} i t => ⟨⟨act X i t, (actCont X i).comp (continuous_const.prodMk continuous_id)⟩,
      actBase X i t⟩) (fun _ ih {_ _} i t => loopMap (ih (up i) t))

lemma layerCont (k : ℕ) (i : Arrow p a b) :
    Continuous (fun z : D p × layer X a k => onLayer X k i z.1 z.2) := by
  induction k generalizing a b with
  | zero => exact actCont X i
  | succ k ih =>
    apply (Path.continuous_uncurry_iff (g := fun z : D p × layer X a (k+1) =>
      asPath (onLayer X (k+1) i z.1 z.2))).mp
    have h := Path.continuous_uncurry_iff.mpr
      (show Continuous (fun x : layer X a (k+1) => asPath x) from continuous_id)
    exact (ih (up i)).comp
      (continuous_fst.fst.prodMk (h.comp (continuous_fst.snd.prodMk continuous_snd)))

lemma layerTrans (i : Arrow p a b) (t : D p) (k : ℕ) (x : layer X a k) :
    onLayer X (k+1) i t (trans X a k x) = trans X b k (onLayer X k i t x) := by
  induction k generalizing a b with
  | zero => exact loop_ext fun s => circleSquare X i t s x
  | succ k ih => exact loop_ext fun s => ih (up i) (asPath x s)

lemma layerZero (t : D p) (k : ℕ) (x : layer X a k) :
    onLayer X k (⟨_,.zero⟩ : Arrow p a b) t x = (layer X b k).point := by
  induction k generalizing a b with
  | zero => exact actZero X t x
  | succ k ih => exact loop_ext fun s => ih (a := a+1) (b := b+1) (asPath x s)

lemma layerIdent (t : D p) (k : ℕ) (x : layer X a k) :
    onLayer X k (⟨_,.identArrow⟩ : Arrow p a a) t x = x := by
  induction k generalizing a with
  | zero => exact actIdent X t x
  | succ k ih =>
    have h : up (⟨_,.identArrow⟩ : Arrow p a a) = ⟨_,.identArrow⟩ := by
      apply Subtype.ext
      ext u : 1
      exact shift_unit _
    apply loop_ext
    intro s
    change onLayer X k (up (⟨_,.identArrow⟩ : Arrow p a a)) t (asPath x s) = _
    rw [h]
    exact ih (asPath x s)

lemma layerPull (i : Arrow p a b) (f : p ⟶ q) (t : D q) (k : ℕ) (x : layer X a k) :
    onLayer X k (pull f i) t x = onLayer X k i (t.map f.unop) x := by
  induction k generalizing a b with
  | zero => exact actPull X i f t x
  | succ k ih => exact loop_ext fun s => ih (up i) (asPath x s)

lemma layerComp (i : Arrow p a b) (j : Arrow p b c) (l : Arrow p a c)
    (h : ∀ t, l.val t = compose (j.val t) (i.val t))
    (t : D p) (k : ℕ) (x : layer X a k) :
    onLayer X k l t x = onLayer X k j t (onLayer X k i t x) := by
  induction k generalizing a b c with
  | zero => exact actComp X i j l h t x
  | succ k ih =>
    have e (u : D p) : (up l).val u = compose ((up j).val u) ((up i).val u) := by
      rw [upVal, h, shift_comp, upVal, upVal]
    exact loop_ext fun s => ih _ _ _ e (asPath x s)

lemma layerNatural {Y : SimSpec.{u}} (f : X ⟶ Y) (i : Arrow p a b)
    (t : D p) (k : ℕ) (x : layer X a k) :
    (loopTowerMap (R.map f).hom k).level b (onLayer X k i t x) =
      onLayer Y k i t ((loopTowerMap (R.map f).hom k).level a x) := by
  induction k generalizing a b with
  | zero => exact actNatural X f i t x
  | succ k ih => exact loop_ext fun s => ih (up i) (asPath x s)

open Telescope
open private continuous_into_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_LoopTelescope

def onStage (i : Arrow p a b) (t : D p) : BasedMap (stage X a) (stage X b) :=
  telescopeMap (fun k => onLayer X k i t) (layerTrans X i t)

abbrev rawStage (a : ℕ) := omegaRawStage (R.obj X).obj a

lemma stageCont (i : Arrow p a b) :
    Continuous (fun z : D p × stage X a => onStage X i z.1 z.2) := by
  let : T2Space (D p) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  have h : Continuous (fun z : D p × rawStage X a =>
      rawTelescopeMap (fun k => onLayer X k i z.1) (layerTrans X i z.1) z.2) := by
    apply (isQuotientMap_quot_mk (r := TelescopeRel (layer X a) (trans X a))).continuous_lift_prod_right
    let g (z : Σ k, (I × layer X a k) × D p) :=
      rawTelescopeStrip (trans X b) z.1 (z.2.1.1, onLayer X z.1 i z.2.2 z.2.1.2)
    have hg : Continuous g := continuous_sigma fun k =>
      (rawTelescopeStrip (trans X b) k).continuous.comp
        (continuous_fst.fst.prodMk ((layerCont X k i).comp
          (continuous_snd.prodMk continuous_fst.snd)))
    exact (hg.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap
  let : UCompactlyGeneratedSpace.{u} (stage X a) := ((T.obj (R.obj X)).property a).1
  let := LevelModel.compactLeft (D p) (stage X a)
  let d : C(D p × stage X a,D p × rawStage X a) :=
    (ContinuousMap.id _).prodMap (telescopeToRaw (R.obj X).obj a).hom
  exact @continuous_into_kification (D p × stage X a) (rawStage X b) _ _ _ _
    (@Continuous.comp (D p × stage X a) (D p × rawStage X a) (rawStage X b) _ _ _ d _ h d.continuous)

def actionSimplex (i : Arrow p a b) (x : (sing (stage X a)).obj p) :
    (sing (stage X b)).obj p :=
  pack (A := stage X b) ⟨_,(stageCont X i).comp
    (continuous_id.prodMk (ev (A := stage X a) x).continuous)⟩

lemma stagePull (i : Arrow p a b) (f : p ⟶ q) (t : D q) (x : stage X a) :
    onStage X (pull f i) t x = onStage X i (t.map f.unop) x := by
  refine Quot.inductionOn x ?_
  rintro ⟨k,s,y⟩
  exact congrArg (telescopeMk (trans X b) k s) (layerPull X i f t k y)

lemma stageZero (t : D p) (x : stage X a) :
    onStage X (⟨_,.zero⟩ : Arrow p a b) t x = (stage X b).point := by
  refine Quot.inductionOn x ?_
  rintro ⟨k,s,y⟩
  refine (congrArg (telescopeMk (trans X b) k s) (layerZero X (b := b) t k y)).trans ?_
  exact Quot.sound (TelescopeRel.ray k s)

lemma stageIdent (t : D p) (x : stage X a) :
    onStage X (⟨_,.identArrow⟩ : Arrow p a a) t x = x := by
  refine Quot.inductionOn x ?_
  rintro ⟨k,s,y⟩
  exact congrArg (telescopeMk (trans X a) k s) (layerIdent X t k y)

lemma stageComp (i : Arrow p a b) (j : Arrow p b c) (l : Arrow p a c)
    (h : ∀ t, l.val t = compose (j.val t) (i.val t)) (t : D p) (x : stage X a) :
    onStage X l t x = onStage X j t (onStage X i t x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨k,s,y⟩
  exact congrArg (telescopeMk (trans X c) k s) (layerComp X i j l h t k y)

lemma stageNatural {Y : SimSpec.{u}} (f : X ⟶ Y) (i : Arrow p a b) (t : D p) (x : stage X a) :
    (T.map (R.map f)).hom.level b (onStage X i t x) =
      onStage Y i t ((T.map (R.map f)).hom.level a x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨k,s,y⟩
  exact congrArg (telescopeMk (trans Y b) k s) (layerNatural X f i t k y)

def diagramObj : SimSpec.{u} where
  level n := singularLevel (stage X n)
  act := actionSimplex X
  nat := by
    intro p q m n f i x
    apply (TopCat.toSSetObjEquiv (TopCat.of (stage X n)) q).injective
    ext t
    exact (stagePull X i f t (ev (A := stage X m) x (t.map f.unop))).symm
  zero := by
    intro q m n x
    apply (TopCat.toSSetObjEquiv (TopCat.of (stage X n)) q).injective
    ext t
    exact stageZero X t (ev (A := stage X m) x t)
  base := by
    intro q m n i
    apply (TopCat.toSSetObjEquiv (TopCat.of (stage X n)) q).injective
    ext t
    exact (onStage X i t).point_eq
  ident := by
    intro q n x
    apply (TopCat.toSSetObjEquiv (TopCat.of (stage X n)) q).injective
    ext t
    exact stageIdent X t (ev (A := stage X n) x t)
  comp := by
    intro q m n l i j k h x
    apply (TopCat.toSSetObjEquiv (TopCat.of (stage X l)) q).injective
    ext t
    exact stageComp X i j k h t (ev (A := stage X m) x t)

def diagram : SimSpec.{u} ⥤ SimSpec.{u} where
  obj := diagramObj
  map {A B} f := (show Hom (diagramObj A) (diagramObj B) from
    { app := stageMap f
      pt := by
        intro n q
        apply (TopCat.toSSetObjEquiv (TopCat.of (stage B n)) q).injective
        ext t
        exact ((T.map (R.map f)).hom.level n).point_eq
      nat := by
        intro q m n i x
        apply (TopCat.toSSetObjEquiv (TopCat.of (stage B n)) q).injective
        ext t
        exact stageNatural A f i t (ev (A := stage A m) x t) })
  map_id A := by
    apply Hom.ext
    funext n
    change stageMap (𝟙 A) n = 𝟙 (sing (stage A n))
    unfold stageMap
    rw [R.map_id,T.map_id]
    rfl
  map_comp f g := by
    apply Hom.ext
    funext n
    change stageMap (f ≫ g) n = stageMap f n ≫ stageMap g n
    unfold stageMap
    rw [R.map_comp,T.map_comp]
    rfl

lemma unitValue (n : ℕ) (x : (X.level n).obj.obj p) (t : D p) :
    ev (A := stage X n) ((stageUnit X n).app p x) t =
      (ι.app (R.obj X)).hom.level n (realizationChart x t) := by
  change (ι.app (R.obj X)).hom.level n
    ((show SimplexCategory.toTop.{u}.obj p.unop ⟶ SSet.toTop.obj (X.level n).obj from
      ((sSetTopAdj.unit.app (X.level n).obj).app p x).down) ⟨t⟩) = _
  rw [sSetTopAdj_unit_app_app_down]
  rfl

def unitHom : X ⟶ diagram.obj X := (show Hom X (diagram.obj X) from
  { app := stageUnit X
    pt := by
      intro n q
      apply (TopCat.toSSetObjEquiv (TopCat.of (stage X n)) q).injective
      ext t
      exact (unitValue X n _ t).trans
        ((congrArg ((ι.app (R.obj X)).hom.level n) (chart_pt _ q t)).trans
          ((ι.app (R.obj X)).hom.level n).point_eq)
    nat := by
      intro q m n i x
      apply (TopCat.toSSetObjEquiv (TopCat.of (stage X n)) q).injective
      ext t
      refine (unitValue X n (X.act i x) t).trans ?_
      change _ = onStage X i t (ev (A := stage X m) ((stageUnit X m).app q x) t)
      rw [unitValue, ← actSelf]
      rfl })

def telescopeAction : Telescope.Action.{u} where
  diagram := diagram
  unit := {
    app := unitHom
    naturality := by
      intro A B f
      apply Hom.ext
      funext n
      change (show Hom A B from f).app n ≫ stageUnit B n = stageUnit A n ≫ stageMap f n
      apply NatTrans.ext
      funext q
      apply ConcreteCategory.hom_ext
      intro x
      apply (TopCat.toSSetObjEquiv (TopCat.of (stage B n)) q).injective
      ext t
      refine (unitValue B n (((show Hom A B from f).app n).app q x) t).trans ?_
      change _ = (T.map (R.map f)).hom.level n
        (ev (A := stage A n) ((stageUnit A n).app q x) t)
      erw [unitValue, ← level_chart]
      exact congrArg (fun g => (show R.obj A ⟶ T.obj (R.obj B) from g).hom.level n
        (realizationChart x t)) (ι.naturality (R.map f)) }
  identify _ _ := Iso.refl _
  maps _ _ := by simp; rfl
  units _ _ := by simp; rfl

end ParameterAction
namespace LoopProof
open CategoryTheory.Limits HomotopicalAlgebra CategoryTheory.MonoidalClosed
open SSet.modelCategoryQuillen
open KTheoryFoundations.Topology KTheoryFoundations.KanHomotopyPullback
open private mono_cylinder_ends insertEnd intervalConst intervalMin intervalMin_apply
  shortenAlong comp_shortenAlong shortenAlong_zero shortenAlong_one shortenAlong_eval_zero
  realizedCylinder realizedCylinder_zero realizedCylinder_one realizedCylinder_projections
  evalRight from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanHomotopyPullback
open private changeLeft weak_changeLeft realizedMonoDeformation from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SimplicialFiberCriterion
open private realizationMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
abbrev Pt : SSet.{u} := Δ[0]
abbrev Iv : SSet.{u} := Δ[1]
abbrev term (X : SSet.{u}) : X ⟶ Pt := SSet.stdSimplex.isTerminalObj₀.from _

abbrev pairPt := Pt.{u} ⨿ Pt.{u}
def ends : pairPt.{u} ⟶ Iv :=
  coprod.desc (SSet.ι₀ : Pt ⟶ _) SSet.ι₁ ≫ snd _ _

instance : Mono ends.{u} := by
  have : Mono (snd Pt.{u} Iv) := by
    constructor
    intro W f g h
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact h
  have := mono_cylinder_ends Pt.{u}
  unfold ends
  infer_instance

instance ptKan : SSet.KanComplex Pt.{u} := by
  have : IsIso (terminal.from Pt.{u}) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀.{u} terminalIsTerminal (terminal.from Pt.{u})
  exact (show IsFibrant Pt.{u} from ⟨MorphismProperty.of_isIso _ _⟩)

def cofan (A : SSet.{u}) := BinaryCofan.mk
    ((coprod.inl : Pt ⟶ pairPt.{u}) ▷ A) ((coprod.inr : Pt ⟶ pairPt.{u}) ▷ A)

def coLim (A : SSet.{u}) : IsColimit (cofan A) :=
  (isColimitMapCoconeBinaryCofanEquiv (tensorRight A) _ _)
    (isColimitOfPreserves (tensorRight A) (coprodIsCoprod Pt.{u} Pt.{u}))

lemma restrictEnd {A B : SSet.{u}} (r : A ⟶ SimplicialPaths B) (j : Fin 2) :
    (intervalConst j Pt) ▷ A ≫ uncurry r = snd Pt A ≫ r ≫ pathEnd j B := by
  rw [comp_pathEnd, ← Category.assoc]
  congr 1

lemma freeLift {U V B : SSet.{u}} [SSet.KanComplex B] {i : U ⟶ V}
    (hi : SSet.modelCategoryQuillen.J i)
    (a : U ⟶ SimplicialPaths B) (b c : V ⟶ B)
    (h₀ : a ≫ pathEnd 0 B = i ≫ b) (h₁ : a ≫ pathEnd 1 B = i ≫ c) :
    ∃ r : V ⟶ SimplicialPaths B, i ≫ r = a ∧ r ≫ pathEnd 0 B = b ∧ r ≫ pathEnd 1 B = c := by
  let d : pairPt ⊗ V ⟶ B := BinaryCofan.IsColimit.desc (coLim V) (snd _ _ ≫ b) (snd _ _ ≫ c)
  have dl : (coprod.inl : Pt ⟶ pairPt.{u}) ▷ V ≫ d = snd _ _ ≫ b :=
    BinaryCofan.IsColimit.inl_desc (coLim V) _ _
  have dr : (coprod.inr : Pt ⟶ pairPt.{u}) ▷ V ≫ d = snd _ _ ≫ c :=
    BinaryCofan.IsColimit.inr_desc (coLim V) _ _
  have el : (coprod.inl : Pt ⟶ pairPt.{u}) ≫ ends = intervalConst 0 Pt := by
    simp [ends]; rfl
  have er : (coprod.inr : Pt ⟶ pairPt.{u}) ≫ ends = intervalConst 1 Pt := by
    simp [ends]; rfl
  let π := (MonoidalClosed.pre ends).app B
  have : HasLiftingProperty i π :=
    (SSet.modelCategoryQuillen.fibration_iff π).mp (by unfold π; infer_instance) i hi
  have sq : CommSq a i π (curry d) := by
    constructor
    apply uncurry_injective
    unfold π
    rw [uncurry_pre_app,uncurry_natural_left,uncurry_curry]
    apply BinaryCofan.IsColimit.hom_ext (coLim U)
    · change (coprod.inl : Pt ⟶ pairPt.{u}) ▷ U ≫ _ = _ ▷ U ≫ _
      rw [← Category.assoc, ← comp_whiskerRight, el, restrictEnd, h₀,
        ← whisker_exchange_assoc, dl, whiskerLeft_snd_assoc]
    · change (coprod.inr : Pt ⟶ pairPt.{u}) ▷ U ≫ _ = _ ▷ U ≫ _
      rw [← Category.assoc, ← comp_whiskerRight, er, restrictEnd, h₁,
        ← whisker_exchange_assoc, dr, whiskerLeft_snd_assoc]
  have h : ends ▷ V ≫ uncurry sq.lift = d := by
    rw [← uncurry_pre_app, show sq.lift ≫ (MonoidalClosed.pre ends).app B = curry d from sq.fac_right,
      uncurry_curry]
  have ep : Epi (snd Pt.{u} V) := epi_of_epi_fac (lift_snd (term V) (𝟙 V))
  refine ⟨sq.lift,sq.fac_left, (cancel_epi (snd Pt.{u} V)).mp ?_, (cancel_epi (snd Pt.{u} V)).mp ?_⟩
  · rw [← restrictEnd, ← el, comp_whiskerRight, Category.assoc, h, dl]
  · rw [← restrictEnd, ← er, comp_whiskerRight, Category.assoc, h, dr]

variable (B : Based.{u})

def point : Pt ⟶ B.obj := SSet.const (B.pt (op ⦋0⦌))

abbrev P := pullback (point B) (pathEnd 0 B.obj)
abbrev paths : P B ⟶ SimplicialPaths B.obj := pullback.snd _ _
abbrev proj : P B ⟶ Pt := pullback.fst _ _
def finish := paths B ≫ pathEnd 1 B.obj

lemma starts : paths B ≫ pathEnd 0 B.obj = proj B ≫ point B :=
  pullback.condition.symm

instance finishFib [SSet.KanComplex B.obj] : Fibration (finish B) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).mpr
  intro U V i hi
  constructor
  intro a b sq
  have h₀ : (a ≫ paths B) ≫ pathEnd 0 B.obj = i ≫ term V ≫ point B := by
    rw [Category.assoc, starts, ← Category.assoc, ← Category.assoc]
    congr 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨r,hr,h0,h1⟩ := freeLift hi (a ≫ paths B) _ b h₀ (by rw [Category.assoc]; exact sq.w)
  exact ⟨⟨pullback.lift (term V) r h0.symm, by
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc,pullback.lift_snd,hr], by
      unfold finish paths
      rw [pullback.lift_snd_assoc,h1]⟩⟩

instance pKan [SSet.KanComplex B.obj] : SSet.KanComplex (P B) :=
  isFibrant_of_fibration (finish B)

def base : Pt ⟶ P B :=
  pullback.lift (𝟙 _) (point B ≫ constantPaths Iv B.obj) (by simp [Iv])

lemma base_finish : base B ≫ finish B = point B := by
  simp [base,finish,paths,Iv]

def shrink : P B ⊗ Iv ⟶ P B :=
  pullback.lift (fst _ _ ≫ proj B)
    (shortenAlong (fst _ _ ≫ paths B) (snd _ _)) (by
      rw [shortenAlong_eval_zero,Category.assoc,Category.assoc,starts])

lemma shrink0 : SSet.ι₀ ≫ shrink B = proj B ≫ base B := by
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp [shrink, base, comp_shortenAlong]
    erw [shortenAlong_zero, ← Category.assoc, starts, Category.assoc]

lemma shrink1 : SSet.ι₁ ≫ shrink B = 𝟙 (P B) := by
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp [shrink, comp_shortenAlong]
    exact shortenAlong_one _

lemma min_one_left {A : SSet.{u}} (f : A ⟶ Iv) :
    lift (intervalConst 1 A) f ≫ intervalMin = f := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  ext k
  exact congrArg Fin.val (min_eq_right (Fin.le_last (SSet.stdSimplex.asOrderHom (f.app m x) k)))

lemma shrink_finish : shrink B ≫ finish B = (paths B ▷ Iv) ≫ evalRight B.obj := by
  unfold finish paths shrink
  rw [pullback.lift_snd_assoc, comp_pathEnd,shortenAlong,uncurry_curry]
  simp only [insertEnd,comp_lift_assoc,lift_fst,lift_snd_assoc,Category.id_comp]
  rw [show SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      intervalConst 1 (P B ⊗ Iv) from rfl, min_one_left]
  rfl

lemma baseWeak : HPi.Spec.weakEquivalence (realization.map (base B)).hom := by
  apply HWeakLaws.ofHomotopyInverse
  refine ⟨(realization.map (proj B)).hom,?_,?_⟩
  · rw [← TopCat.hom_comp, ← realization.map_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (base B ≫ proj B) (𝟙 _), realization.map_id]
    exact .refl _
  · have h := simplicialCylinderHomotopy (shrink B) (shrink0 B) (shrink1 B)
    rw [realization.map_comp,realization.map_id] at h
    exact h

abbrev F := (realization.map (finish B)).hom
abbrev G := (realization.map (point B)).hom
abbrev J₀ := realization.map (base B)

lemma gconst (z : realization.obj Pt.{u}) : G B z = (space B).point :=
  realizationMap_const _ _

lemma fconst (z : realization.obj Pt.{u}) : F B (J₀ B z) = (space B).point := by
  change realization.map (finish B) (realization.map (base B) z) = _
  rw [← TopCat.comp_app, ← realization.map_comp, base_finish]
  exact gconst B z

def H : C(realization.obj (P B) × I, realization.obj (P B)) :=
  (realization.map (shrink B)).hom.comp (realizedCylinder _)

lemma h0 (x : realization.obj (P B)) :
    H B (x,0) = J₀ B (realization.map (proj B) x) := by
  change realization.map (shrink B) (realizedCylinder _ _) = _
  rw [realizedCylinder_zero,← TopCat.comp_app,← realization.map_comp,shrink0,realization.map_comp]
  rfl

lemma h1 (x : realization.obj (P B)) : H B (x,1) = x := by
  change realization.map (shrink B) (realizedCylinder _ _) = _
  rw [realizedCylinder_one,← TopCat.comp_app,← realization.map_comp,shrink1,realization.map_id]
  rfl

open private realizedCylinder_natural from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanHomotopyPullback

lemma hFinish (x : realization.obj (P B)) (s : I) :
    F B (H B (x,s)) = realizePath B.obj (realization.map (paths B) x) s := by
  change realization.map (finish B) (realization.map (shrink B) (realizedCylinder _ _)) = _
  rw [← TopCat.comp_app,← realization.map_comp,shrink_finish,realization.map_comp,
    TopCat.comp_app,realizedCylinder_natural]
  rfl

def includeLoop : C(loops (space B), PathHomotopyPullback ((F B).comp (J₀ B).hom) (G B)) :=
  ⟨fun x => ⟨((default,default),(asPath x).toContinuousMap),
    (asPath x).source.trans (fconst B _).symm,
    (asPath x).target.trans (gconst B _).symm⟩,
    (continuous_const.prodMk (show Continuous (fun x : loops (space B) =>
      (asPath x).toContinuousMap) from continuous_induced_dom)).subtype_mk _⟩

lemma includeWeak : HPi.Spec.weakEquivalence (includeLoop B) := by
  apply HWeakLaws.ofHomotopyInverse
  let r : C(PathHomotopyPullback ((F B).comp (J₀ B).hom) (G B), loops (space B)) :=
    ⟨fun p => ⟨p.val.2, p.property.1.trans (fconst B _), p.property.2.trans (gconst B _)⟩,
      continuous_induced_rng.mpr (continuous_snd.comp continuous_induced_dom)⟩
  refine ⟨r,.refl _,?_⟩
  have he : (includeLoop B).comp r = ContinuousMap.id _ := by
    ext p : 1
    apply Subtype.ext
    exact Prod.ext (Subsingleton.elim _ _) rfl
  rw [he]

def includePath := (changeLeft (J₀ B) (F B) (G B)).comp (includeLoop B)

lemma includePathWeak : HPi.Spec.weakEquivalence (includePath B) := by
  have hmono : Mono (base B) := by
    constructor
    intro A f g _
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨d⟩ := realizedMonoDeformation (base B) ((whiteheadCompatibility _).mpr (baseWeak B))
  exact (HWeakLaws.twoOfThree _ _).1 (includeWeak B)
    ((whiteheadCompatibility _).mp (weak_changeLeft d (F B) (G B)))

abbrev fiber := pullback (finish B) (point B)
abbrev leg : fiber B ⟶ P B := pullback.fst _ _
abbrev foot : fiber B ⟶ Pt := pullback.snd _ _
abbrev X₀ := realization.obj (fiber B)
abbrev A := (realization.map (leg B)).hom
abbrev C₀ := (realization.map (foot B)).hom

lemma agree (x : X₀ B) : F B (A B x) = G B (C₀ B x) := by
  change realization.map (finish B) (realization.map (pullback.fst _ _) x) =
    realization.map (point B) (realization.map (pullback.snd _ _) x)
  rw [← TopCat.comp_app,← TopCat.comp_app,← realization.map_comp,
    ← realization.map_comp,pullback.condition]

def sweep : C(X₀ B × I, realization.obj (P B)) :=
  (H B).comp ((A B).prodMap (ContinuousMap.id _))

def traceLoop : C(X₀ B, loops (space B)) :=
  ⟨fun x => ⟨((F B).comp (sweep B)).curry x, by
      change F B (H B (A B x,0)) = _
      rw [h0,fconst], by
      change F B (H B (A B x,1)) = _
      rw [h1,agree,gconst]⟩,continuous_induced_rng.mpr ((F B).comp (sweep B)).curry.continuous⟩

def sliding : C((I × X₀ B) × I, realization.obj B.obj) :=
  (F B).comp ((sweep B).comp ⟨fun z => (z.1.2,max z.1.1 z.2),
    continuous_fst.snd.prodMk (continuous_fst.fst.max continuous_snd)⟩)

def move : C(I × X₀ B, PathHomotopyPullback (F B) (G B)) :=
  ⟨fun z => ⟨((sweep B (z.2,z.1),C₀ B z.2),(sliding B).curry z), by
      change F B (H B (A B z.2,max z.1 0)) = F B (H B (A B z.2,z.1))
      erw [max_eq_left (bot_le : (0 : I) ≤ _)], by
      change F B (H B (A B z.2,max z.1 1)) = _
      erw [max_eq_right (le_top : _ ≤ (1 : I)),h1,agree]⟩,
    ((((sweep B).continuous.comp continuous_swap).prodMk ((C₀ B).continuous.comp continuous_snd)).prodMk
      (sliding B).curry.continuous).subtype_mk _⟩

lemma traceWeak [SSet.KanComplex B.obj] : HPi.Spec.weakEquivalence (traceLoop B) := by
  have hom : ((includePath B).comp (traceLoop B)).Homotopic
      (kanPullbackComparison (finish B) (point B)) := by
    refine ⟨⟨move B, ?_, ?_⟩⟩
    · intro x
      apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext
        · change H B (A B x,0) = J₀ B default
          rw [h0,Subsingleton.elim (realization.map (proj B) (A B x)) default]
        · exact Subsingleton.elim _ _
      · ext t : 1
        change F B (H B (A B x,max 0 t)) = F B (H B (A B x,t))
        erw [max_eq_right (bot_le : (0 : I) ≤ _)]
    · intro x
      apply Subtype.ext
      apply Prod.ext
      · exact Prod.ext (h1 B (A B x)) rfl
      · ext t : 1
        change F B (H B (A B x,max 1 t)) = F B (A B x)
        erw [max_eq_left (le_top : _ ≤ (1 : I)),h1]
  exact (HWeakLaws.twoOfThree _ _).2.1 (includePathWeak B)
    ((HWeakLaws.homotopyInvariant hom).mpr ((whiteheadCompatibility _).mp
      (kanPullbackWeakEquivalence_of_leftFibration (finish B) (point B))))

def evalPathMap := uncurry (leg B ≫ paths B)

lemma evalEnd (i : Fin 2) : insertEnd i (fiber B) ≫ evalPathMap B = foot B ≫ point B := by
  unfold evalPathMap
  rw [← comp_pathEnd,Category.assoc]
  fin_cases i
  · change leg B ≫ paths B ≫ pathEnd 0 B.obj = _
    rw [starts, ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (leg B ≫ proj B) (foot B)]
  · exact pullback.condition

lemma point_eval {q : Deg} (z : Pt.{u}.obj q) : (point B).app q z = B.pt q :=
  B.nat (SimplexCategory.const q.unop ⦋0⦌ 0).op

def low {q : Deg} (s : Iv.{u}.obj q) : Edge q :=
  SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s)

def high {q : Deg} (s : Edge q) : Iv.{u}.obj q :=
  SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s)

def readLoop (q : Deg) (x : (fiber B).obj q) : LoopSimplex B q where
  eval r f s := (evalPathMap B).app r (high s,(fiber B).map f x)
  ends := by
    intro r f i
    exact (congrArg (fun k : fiber B ⟶ B.obj => k.app r ((fiber B).map f x)) (evalEnd B i)).trans
      (point_eval B ((foot B).app r ((fiber B).map f x)))
  nat := by
    intro r w g f s
    rw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg (fun k => (show (Iv ⊗ fiber B).obj r ⟶ B.obj.obj w from k)
        (high s,(fiber B).map f x)) ((evalPathMap B).naturality g)).symm

variable {B} {L : SSet.{u}} (e : ∀ q, L.obj q ≃ LoopSimplex B q)
  (hn : ∀ p q (f : p ⟶ q) x r g s, (e q (L.map f x)).eval r g s =
      (e p x).eval r (f ≫ g) s)

lemma loopExt {p : Deg} {x y : LoopSimplex B p} (h : ∀ q f s, x.eval q f s = y.eval q f s) :
    x = y := by
  cases x
  cases y
  congr
  funext q f s
  exact h q f s

include hn in
def write : Iv ⊗ L ⟶ B.obj where
  app q := TypeCat.ofHom fun z => (e q z.2).eval q (𝟙 q) (low z.1)
  naturality p q f := by
    apply ConcreteCategory.hom_ext
    intro z
    change (e q (L.map f z.2)).eval q (𝟙 q) (low (Iv.map f z.1)) =
      B.obj.map f ((e p z.2).eval p (𝟙 p) (low z.1))
    rw [hn,LoopSimplex.nat,Category.id_comp,Category.comp_id]
    rfl


include hn in
def decode : fiber B ⟶ L where
  app q := TypeCat.ofHom fun x => (e q).symm (readLoop B q x)
  naturality p q f := by
    apply ConcreteCategory.hom_ext
    intro z
    change (e q).symm (readLoop B q ((fiber B).map f z)) =
      L.map f ((e p).symm (readLoop B p z))
    apply (e q).injective
    rw [Equiv.apply_symm_apply]
    apply loopExt
    intro r g s
    rw [hn,Equiv.apply_symm_apply]
    simp only [readLoop, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

lemma writeEnd (i : Fin 2) :
    curry (write e hn) ≫ pathEnd i B.obj = term L ≫ point B := by
  rw [comp_pathEnd,uncurry_curry]
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro x
  exact ((e q x).ends q (𝟙 q) i).trans (point_eval B ((term L).app q x)).symm

def encodeFirst : L ⟶ P B :=
  pullback.lift (term L) (curry (write e hn)) (writeEnd e hn 0).symm

def encode : L ⟶ fiber B :=
  pullback.lift (encodeFirst e hn) (term L) (by
    unfold encodeFirst finish paths
    rw [pullback.lift_snd_assoc,writeEnd])

lemma encoded : encode e hn ≫ leg B ≫ paths B = curry (write e hn) := by
  unfold encode leg paths encodeFirst
  erw [pullback.lift_fst_assoc,pullback.lift_snd]

lemma encodeEval : Iv ◁ encode e hn ≫ evalPathMap B = write e hn := by
  unfold evalPathMap
  rw [← uncurry_natural_left,encoded,uncurry_curry]

lemma decoded : Iv ◁ decode e hn ≫ write e hn = evalPathMap B := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro z
  change (e q ((e q).symm (readLoop B q z.2))).eval q (𝟙 q) (low z.1) = _
  rw [Equiv.apply_symm_apply]
  unfold readLoop
  dsimp only
  erw [(fiber B).map_id]
  rfl

def loopIso : L ≅ fiber B where
  hom := encode e hn
  inv := decode e hn
  hom_inv_id := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    change (e q).symm (readLoop B q ((encode e hn).app q x)) = x
    apply (e q).injective
    rw [Equiv.apply_symm_apply]
    apply loopExt
    intro r g s
    change (evalPathMap B).app r (high s, (fiber B).map g ((encode e hn).app q x)) = _
    have n : (fiber B).map g ((encode e hn).app q x) = (encode e hn).app r (L.map g x) :=
      (ConcreteCategory.congr_hom ((encode e hn).naturality g) x).symm
    rw [n]
    refine (congrArg (fun k : Iv ⊗ L ⟶ B.obj => k.app r (high s,L.map g x))
      (encodeEval e hn)).trans ?_
    change (e r (L.map g x)).eval r (𝟙 r) s = _
    rw [hn,Category.comp_id]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · change ((decode e hn ≫ encode e hn) ≫ leg B) ≫ paths B =
          (𝟙 _ ≫ leg B) ≫ paths B
        rw [Category.assoc,Category.assoc,encoded,Category.id_comp]
        apply uncurry_injective
        rw [uncurry_natural_left,uncurry_curry]
        exact decoded e hn
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

open private productInverse productInverse_projection from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

lemma cylinderChart {q : Deg} (x : L.obj q) (t : D q) (s : Edge q) :
    realizedCylinder L (realizationChart x t, time s t) =
      realizationChart (X := L ⊗ Iv.{u}) (x, high s) t := by
  have h := productInverse_projection L Iv.{u}
    (realizationChart (X := L ⊗ Iv.{u}) (x,high s) t)
  change productInverse (realization.map (fst _ _) _,realization.map (snd _ _) _) = _ at h
  erw [realizationChart_naturality, realizationChart_naturality] at h
  have ht : SSet.stdSimplex.toTopObjIsoI.{u}.inv (ULift.up (time s t)) =
      realizationChart (high.{u} s) t := by
    apply (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).injective
    change SSet.stdSimplex.toTopObjIsoI.hom (SSet.stdSimplex.toTopObjIsoI.inv _) =
      TopCat.stdSimplexHomeomorphI (SimplexCategory.toTopHomeo ⦋1⦌ (realizationChart (high s) t))
    erw [Iso.inv_hom_id_apply, standardSimplex_chart,time_eq]
    rfl
  change productInverse (X := L) (Y := Iv.{u}) (realizationChart x t,
    SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (time s t))) = _
  rw [ht]
  exact h

lemma traceEval {q : Deg} (x : L.obj q) (t : D q) (s : Edge q) :
    asPath (traceLoop B (realization.map (encode e hn) (realizationChart x t))) (time s t) =
      realizationChart ((e q x).eval q (𝟙 q) s) t := by
  change F B (H B (realization.map (leg B) (realization.map (encode e hn)
    (realizationChart x t)), time s t)) = _
  rw [hFinish,← TopCat.comp_app,← TopCat.comp_app, ← realization.map_comp,
    ← realization.map_comp, ← Category.assoc]
  erw [Category.assoc,encoded]
  change realization.map (evalRight B.obj) (realizedCylinder (SimplicialPaths B.obj)
    (realization.map (curry (write e hn)) (realizationChart x t),time s t)) = _
  erw [← realizedCylinder_natural,← TopCat.comp_app,← realization.map_comp]
  have he : (curry (write e hn) ▷ Iv) ≫ evalRight B.obj = (β_ L Iv).hom ≫ write e hn := by
    rw [evalRight,BraidedCategory.braiding_naturality_left_assoc,← uncurry_eq, uncurry_curry]
  erw [he,cylinderChart,realizationChart_naturality]
  rfl

theorem loopComparison : LoopComparison.{u} := by
  intro B hb L e hn
  let : SSet.KanComplex B.obj := hb
  refine ⟨(traceLoop B).comp (realization.map (loopIso e hn).hom).hom,
    (HWeakLaws.twoOfThree _ _).1 (Telescope.weakIso _) (traceWeak B),?_⟩
  exact fun _ x t s => traceEval e hn x t s

end LoopProof

/-- Singular restriction creates stable equivalences. The forward direction
uses the action on the realized tower. Reflection tests the map against the
singular orthogonal replacements of its source and target. -/
theorem creates
    (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    {A B : Sp.{u}} (f : A ⟶ B) : W f ↔ PermutationSpec.stable (U.map f) :=
  Telescope.createsOfAction ParameterAction.telescopeAction
    (omegaRealization LoopProof.loopComparison) kan f

end IndexGeometry.TOP05.PermutationRestriction
