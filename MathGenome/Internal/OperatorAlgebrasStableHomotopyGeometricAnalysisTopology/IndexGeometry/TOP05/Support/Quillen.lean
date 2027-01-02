import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Quillen
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableModel
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Stable Quillen equivalence for prolongation and restriction

We use the stabilizing maps as in Mandell–May–Schwede–Shipley,
*Model Categories of Diagram Spectra*, Lemmas 10.1–10.3 and Theorem 10.4.
The point and loop objects represent evaluation and its loop space.
Prolongation carries these representing objects and the corresponding
cylinder tests to the orthogonal model.

For the unit, suspension and the stabilizing maps reduce all free spheres
to level zero. We compare mapping cones before and after prolongation
to pass from a cell quotient to an attachment. Finite subwedges and the
countable small object construction give two directed unions.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped unitInterval
namespace IndexGeometry.TOP05.Quillen
open LevelSpec OrthogonalSpec IndexGeometry.TOP05.Sequential StableModelSpec Enriched LevelModel StableModel
universe u

theorem enrichedAdj {K : Type} [TopologicalSpace K] [LocallyCompactSpace K]
    {X : Seq.{u}} {Y : OrthogonalSpectrum.{u}} (f : K → (prolongFunctor.obj X ⟶ Y)) :
    family orth f ↔ family seq (fun k => kanAdjunction.homEquiv X Y (f k)) := by
  constructor
  · intro h n
    exact (h n).comp ((((kanUnit X).hom.level n).hom.continuous.comp continuous_fst).prodMk
      continuous_snd)
  · intro h n
    suffices Continuous (fun p : K × (prolongation X).level n => (f p.1).level n p.2) from
      this.comp continuous_swap
    apply Enriched.param X
    intro i
    exact ((Y.property.continuous i n).comp (continuous_snd.fst.prodMk
      ((h i).comp (continuous_snd.snd.prodMk continuous_fst)))).congr
        fun p => (inj_formula (f p.1) p.2.1 p.2.2).symm

def transportParameter {X : Seq.{u}} {K : Type} [TopologicalSpace K] [LocallyCompactSpace K]
    (Q : Parameter seq X K) : Parameter orth (prolongFunctor.obj X) K where
  obj := prolongFunctor.obj Q.obj
  tag k := prolongFunctor.map (Q.tag k)
  cont := by
    apply (enrichedAdj (X := X) (Y := prolongFunctor.obj Q.obj) (fun k => prolongFunctor.map (Q.tag k))).mpr
    intro n
    have e (k : K) : kanAdjunction.homEquiv X _ (prolongFunctor.map (Q.tag k)) = Q.tag k ≫ kanAdjunction.unit.app Q.obj := by
      exact (kanAdjunction.unit.naturality (Q.tag k)).symm
    simp only [e]
    exact ((kanAdjunction.unit.app Q.obj).hom.level n).hom.continuous.comp (Q.cont n)
  universal Y f h := by
    obtain ⟨g,hg,hu⟩ := Q.universal (restriction.obj Y) (fun k => kanAdjunction.homEquiv X Y (f k)) ((enrichedAdj f).mp h)
    refine ⟨(kanAdjunction.homEquiv _ Y).symm g,?_,?_⟩
    · intro k
      apply (kanAdjunction.homEquiv X Y).injective
      rw [kanAdjunction.homEquiv_naturality_left,Equiv.apply_symm_apply,hg]
    · intro b hb
      apply (kanAdjunction.homEquiv Q.obj Y).injective
      rw [Equiv.apply_symm_apply]
      apply hu
      intro k
      rw [← kanAdjunction.homEquiv_naturality_left,hb]

def transportStabilizer {n : ℕ} (S : Stabilizer (𝟭 Seq.{u}) n) : Stabilizer restriction n where
  A := prolongFunctor.obj S.A
  B := prolongFunctor.obj S.B
  map := prolongFunctor.map S.map
  point X := (kanAdjunction.homEquiv S.B X).trans (S.point _)
  loop X := (kanAdjunction.homEquiv S.A X).trans (S.loop _)
  naturalPoint f g := S.naturalPoint (kanAdjunction.homEquiv _ _ f) (restriction.map g)
  naturalLoop f g t := S.naturalLoop (kanAdjunction.homEquiv _ _ f) (restriction.map g) t
  adj X f := by
    simp only [Equiv.trans_apply,kanAdjunction.homEquiv_naturality_left]
    exact S.adj _ _

local instance : prolongFunctor.{u}.IsLeftAdjoint := kanAdjunction.isLeftAdjoint

def transportCylinder {X Y : Seq.{u}} {i : X ⟶ Y} (C : Cylinder seq i) :
    Cylinder orth (prolongFunctor.map i) where
  interval := transportParameter C.interval
  obj := prolongFunctor.obj C.obj
  leg := prolongFunctor.map C.leg
  track := prolongFunctor.map C.track
  square := C.square.map prolongFunctor

attribute [local instance] bdCompact bdHaus diskCompact diskHaus

def transportBox {X Y : Seq.{u}} {i : X ⟶ Y} {m : ℕ} (B : Box seq i (bd m))
    {j : prolongFunctor.obj X ⟶ prolongFunctor.obj Y} (e : j = prolongFunctor.map i) :
    Box orth j (bd m) where
  a := transportParameter B.a
  b := transportParameter B.b
  c := transportParameter B.c
  d := transportParameter B.d
  ab := prolongFunctor.map B.ab
  ac := prolongFunctor.map B.ac
  bd := prolongFunctor.map B.bd
  cd := prolongFunctor.map B.cd
  hab k := by rw [e]; exact (prolongFunctor.map_comp _ _).symm.trans ((congrArg prolongFunctor.map (B.hab k)).trans (prolongFunctor.map_comp _ _))
  hac k := (prolongFunctor.map_comp _ _).symm.trans (congrArg prolongFunctor.map (B.hac k))
  hbd k := (prolongFunctor.map_comp _ _).symm.trans (congrArg prolongFunctor.map (B.hbd k))
  hcd k := by rw [e]; exact (prolongFunctor.map_comp _ _).symm.trans ((congrArg prolongFunctor.map (B.hcd k)).trans (prolongFunctor.map_comp _ _))
  src := prolongFunctor.obj B.src
  l := prolongFunctor.map B.l
  r := prolongFunctor.map B.r
  square := B.square.map prolongFunctor
  arrow := prolongFunctor.map B.arrow
  left := (prolongFunctor.map_comp _ _).symm.trans (congrArg prolongFunctor.map B.left)
  right := (prolongFunctor.map_comp _ _).symm.trans (congrArg prolongFunctor.map B.right)

def transport (G : Generators seq.{u} (𝟭 _)) : Generators orth restriction where
  levelJ := cylinders orthFree
  lambda n := transportStabilizer (G.lambda n)
  cylinder n := transportCylinder (G.cylinder n)
  box n m := by
    have e : (transportCylinder (G.cylinder n)).inc = prolongFunctor.map (G.cylinder n).inc :=
      (prolongFunctor.map_comp _ _).symm
    exact transportBox (G.box n m) e

theorem restrictFibration (G : Generators seq.{u} (𝟭 _))
    {X Y : OrthogonalSpectrum.{u}} (p : X ⟶ Y) (h : (arrows (transport G)).rlp p) :
    (arrows G).rlp (restriction.map p) := by
  have hf : (gens G.levelJ).rlp (restriction.map p) := by
    rw [cylinderRight]
    exact levelFib _ p h
  rintro A B i (hi|⟨⟨n,m⟩⟩)
  · exact hf i hi
  · apply (kanAdjunction.hasLiftingProperty_iff _ _).mp
    exact h _ (.inr ⟨(n,m)⟩)

theorem quillen : QuillenSpec.pair prolongFunctor.{u} := by
  obtain ⟨G,_,_,_,eq,_⟩ := StableModel.both.{u}.1
  intro X Y i hi
  constructor
  · intro A B p hp
    exact (kanAdjunction.hasLiftingProperty_iff i p).mpr (hi (restriction.map p) hp)
  · intro hw
    have h : (arrows G).rlp.llp i := by rw [eq]; exact ⟨hi,hw⟩
    apply orthLeft (transport G)
    intro A B p hp
    exact (kanAdjunction.hasLiftingProperty_iff i p).mpr (h _ (restrictFibration G p hp))

def good (X : Seq.{u}) : Prop := stableEquivalences (kanAdjunction.unit.app X)

private theorem localCompact (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] : LocallyCompactSpace K := by infer_instance

set_option synthInstance.maxHeartbeats 100000 in
theorem finish (h : ∀ X : Seq.{u}, QuillenSpec.cofibrant X → good X) :
    QuillenSpec.comparison.{u} := by
  refine ⟨prolongFunctor,kanAdjunction,fun _ => rfl,fun _ _ _ => HEq.rfl,?_,
    quillen,fun _ => Iff.rfl,?_⟩
  · intro X Y T f
    constructor
    · intro hf n
      exact (hf n).comp (continuous_fst.prodMk
        (((kanUnit X).hom.level n).hom.continuous.comp continuous_snd))
    · intro hf n
      have : LocallyCompactSpace T := localCompact T
      apply Enriched.param X (T := T)
      intro i
      exact ((Y.property.continuous i n).comp (continuous_snd.fst.prodMk
        ((hf i).comp (continuous_fst.prodMk continuous_snd.snd)))).congr
          fun p => (inj_formula (f p.1) p.2.1 p.2.2).symm
  · intro X hx
    refine ⟨h X hx,?_⟩
    intro Y f
    have : stableEquivalences.{u}.HasTwoOutOfThreeProperty := stableTwo (𝟭 Seq.{u})
    exact ⟨fun hf => stableEquivalences.comp_mem _ _ (h X hx) hf,
      fun hf => stableEquivalences.of_precomp (kanAdjunction.unit.app X) _ (h X hx) hf⟩

open JointGeometry.Spectra.Specs

theorem unitZero (K : Spaces.Objects.{u}) : IsIso (kanAdjunction.unit.app (S K)) := by
  let X := S K
  let Y := F K 0
  obtain ⟨f,hf⟩ := (seqZero K (R K)).surjective (generator K 0)
  obtain ⟨g,hg⟩ := (restrictedFree K X).surjective (BasedMap.id _)
  have hfiso : IsIso f := by
    refine ⟨g,?_,?_⟩
    · apply (seqZero K X).injective
      exact (congrArg (g.hom.level 0).comp hf).trans hg
    · apply (restrictedFree K (R K)).injective
      exact (congrArg (f.hom.level 0).comp hg).trans hf
  let b := (kanAdjunction.homEquiv X Y).symm f
  have hb : kanAdjunction.unit.app X ≫ restriction.map b = f :=
    (kanAdjunction.homEquiv X Y).apply_symm_apply f
  have bij (Z : OrthogonalSpectrum.{u}) : Function.Bijective
      (fun k : Y ⟶ Z => b ≫ k) := by
    let e := (kanAdjunction.homEquiv X Z).trans (Equiv.ofBijective _ (seqZero K (restrict Z)))
    have eq : (fun k : Y ⟶ Z => e (b ≫ k)) = (freeEquiv (K := K) (a := 0) (X := Z)) := by
      funext k
      change ((kanAdjunction.homEquiv X Z (b ≫ k)).hom.level 0).comp _ = _
      rw [kanAdjunction.homEquiv_naturality_right,show kanAdjunction.homEquiv X Y b = f from hb]
      exact congrArg (k.level 0).comp hf
    exact (Function.Bijective.of_comp_iff' e.bijective (fun k : Y ⟶ Z => b ≫ k)).mp
      (show Function.Bijective (fun k : Y ⟶ Z => e (b ≫ k)) by rw [eq]; exact Equiv.bijective _)
  obtain ⟨r,hr⟩ := (bij _).surjective (𝟙 _)
  change b ≫ r = _ at hr
  have : IsIso b := ⟨r,hr,(bij _).injective (by
    rw [← Category.assoc,hr,Category.id_comp,Category.comp_id])⟩
  change IsIso (kanAdjunction.unit.app X)
  rw [← isIso_comp_right_iff _ (restriction.map b),hb]
  exact hfiso

open JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExcision JointGeometry.StableExcision.Specs
open scoped OnePoint

def suspTag (X : Seq.{u}) (s : I) : X ⟶ suspensionFunctor.obj X :=
  ObjectProperty.homMk {
    level _ := ⟨⟨suspMk _ s,(continuous_suspMk _).comp
      (continuous_const.prodMk continuous_id)⟩,suspMk_eq_point (.inr (.inr rfl))⟩
    commute _ _ _ := rfl }

def orthSusp (X : OrthogonalSpectrum.{u}) : OrthogonalSpectrum.{u} :=
  ⟨{level n := suspension (X.val.level n)
    act := fun j => suspMap (orthStep X j)},by
    constructor
    · exact fun n => suspension_isCGWH _ (X.property.convenient n)
    · intro m n
      apply (isQuotientMap_quot_mk (r := _)).continuous_lift_prod_right
      exact (continuous_suspMk _).comp (continuous_snd.fst.prodMk
        ((X.property.continuous m n).comp (continuous_fst.prodMk continuous_snd.snd)))
    · intro m n z
      induction z using Quot.ind with
      | mk p => exact suspMk_eq_point (.inr (.inr (X.property.infinity m n p.2)))
    · intro m n j
      exact (suspMap (orthStep X j)).point_eq
    · intro n z
      induction z using Quot.ind with
      | mk p => exact congrArg (suspMk _ p.1) (X.property.identity n p.2)
    · intro l m n j i z
      induction z using Quot.ind with
      | mk p => exact congrArg (suspMk _ p.1) (X.property.composition j i p.2)⟩

def suspProj (X : Seq.{u}) : P (suspensionFunctor.obj X) ⟶ orthSusp (P X) :=
  (kanAdjunction.homEquiv _ _).symm (suspensionFunctor.map (kanUnit X))

theorem suspLiftCont (X : Seq.{u}) (n : ℕ) :
    Continuous (fun p : I × (P X).val.level n =>
      prolongMap (suspTag X p.1) n p.2) := by
  apply Enriched.param X
  intro i
  exact (injC (suspensionFunctor.obj X) i n).comp (continuous_snd.fst.prodMk
    ((continuous_suspMk _).comp (continuous_fst.prodMk continuous_snd.snd)))

def suspLift (X : Seq.{u}) : orthSusp (P X) ⟶ P (suspensionFunctor.obj X) where
  level n := suspDesc ⟨_,suspLiftCont X n⟩ (by
    rintro ⟨t,x⟩ (h|h|h)
    · exact prolongZero _ (fun _ _ => suspMk_eq_point (.inl h)) n x
    · exact prolongZero _ (fun _ _ => suspMk_eq_point (.inr (.inl h))) n x
    · change x = ((P X).val.level n).point at h
      subst x
      exact (prolongMap (suspTag X t) n).point_eq)
  natural := by
    intro m n j z
    induction z using Quot.ind with
    | mk p => exact (prolongFunctor.map (suspTag X p.1)).natural j p.2

theorem projIso (X : Seq.{u}) : IsIso (suspProj X) := by
  refine ⟨suspLift X,?_,?_⟩
  · apply orthConcrete.ext
    intro n z
    obtain ⟨⟨i,j,y⟩,rfl⟩ := inject_surjective (suspensionFunctor.obj X) n z
    induction y using Quot.ind with
    | mk p =>
      exact congrArg (fun k => inject (suspensionFunctor.obj X) n ⟨i,k,suspMk _ p.1 p.2⟩) (Enriched.indexing.2.1 _ _ j).2.1
  · apply orthConcrete.ext
    intro n z
    induction z using Quot.ind with
    | mk p =>
      obtain ⟨s,x⟩ := p
      obtain ⟨⟨i,j,y⟩,rfl⟩ := inject_surjective X n x
      exact congrArg (fun k => suspMk _ s (inject X n ⟨i,k,y⟩)) (Enriched.indexing.2.1 _ _ j).2.1

theorem stableSusp {X Y : Seq.{u}} (f : X ⟶ Y) :
    stableEquivalences (suspensionFunctor.map f) ↔ stableEquivalences f := by
  obtain ⟨e,he,_⟩ := stableSuspensionComparison.{u}
  have h (j : ℤ) : IsIso (stablePiMap (suspendedMap f.hom) (j+1)) ↔
      IsIso (stablePiMap f.hom j) := by
    rw [← isIso_comp_left_iff (e X.obj j).hom,← he,isIso_comp_right_iff]
  constructor
  · exact fun hs j => (h j).mp (hs (j+1))
  · intro hf j
    obtain ⟨k,rfl⟩ : ∃ k : ℤ, j = k+1 := ⟨j-1,by omega⟩
    exact (h k).mpr (hf k)

theorem goodSusp (X : Seq.{u}) : good (suspensionFunctor.obj X) ↔ good X := by
  have := projIso X
  rw [good,good,← stableSusp (kanAdjunction.unit.app X)]
  have eq : kanAdjunction.unit.app (suspensionFunctor.obj X) ≫ restriction.map (suspProj X) =
      suspensionFunctor.map (kanAdjunction.unit.app X) :=
    (kanAdjunction.homEquiv (suspensionFunctor.obj X) (orthSusp (P X))).apply_symm_apply
      (suspensionFunctor.map (kanUnit X))
  rw [← eq]
  have : stableEquivalences.{u}.HasTwoOutOfThreeProperty := stableTwo (𝟭 Seq.{u})
  have hr : stableEquivalences (restriction.map (suspProj X)) := by
    intro j
    change IsIso ((stableGroupFunctor j).map (restriction.map (suspProj X)))
    infer_instance
  exact ⟨fun h => stableEquivalences.comp_mem _ _ h hr,
    fun h => stableEquivalences.of_postcomp _ _ hr h⟩

open JointGeometry.CWReplacement.Specs

abbrev Step (n : ℕ) := Stabilizer (𝟭 Seq.{u}) n

variable {n : ℕ}
def pt (S : Step.{u} n) := S.point S.B (𝟙 S.B)

theorem pt_apply (S : Step.{u} n) {X : Seq.{u}} (f : S.B ⟶ X) :
    S.point X f = f.hom.level n (pt S) := by
  exact (congrArg (S.point X) (Category.id_comp f).symm).trans (S.naturalPoint (𝟙 S.B) f)

theorem points_inj (S : Step.{u} n) {X : Seq.{u}} {f g : S.B ⟶ X}
    (h : f.hom.level n (pt S) = g.hom.level n (pt S)) : f = g :=
  (S.point X).injective ((pt_apply S f).trans (h.trans (pt_apply S g).symm))

theorem loopRep (S : Step.{u} n) (X : Seq.{u}) :
    Function.Bijective (fun f : suspensionFunctor.obj S.B ⟶ X =>
      adjoint (f.hom.level n) (pt S)) := by
  constructor
  · intro f g h
    apply seqConcrete.ext
    intro i z
    induction z using Quot.ind with
    | mk p =>
      have eq : suspTag S.B p.1 ≫ f = suspTag S.B p.1 ≫ g :=
        points_inj S (congrArg (fun l => asPath (X := X.obj.stage n) l p.1) h)
      exact congrArg (fun k : S.B ⟶ X => k.hom.level i p.2) eq
  · intro l
    obtain ⟨b,hb,he⟩ := pointFamily (U := 𝟭 Seq.{u}) seqConcrete seqPowers S X I
      (asPath l).toContinuousMap
    have e (t : I) : (b t).hom.level n (pt S) = asPath l t :=
      (pt_apply S _).symm.trans (he t)
    have edge (t : I) (ht : t = 0 ∨ t = 1) (i : ℕ) (x : S.B.obj.stage i) :
        (b t).hom.level i x = (X.obj.stage i).point := by
      obtain ⟨z,hz⟩ := seqConcrete.zero S.B X
      have w : b t = z := points_inj S ((e t).trans (Eq.trans (by
        rcases ht with rfl|rfl
        · exact (asPath l).source
        · exact (asPath l).target) (hz n (pt S)).symm))
      rw [w]
      exact hz i x
    let lev (i : ℕ) : BasedMap (suspension (S.B.obj.stage i)) (X.obj.stage i) :=
      suspDesc ⟨fun p => (b p.1).hom.level i p.2,(hb i).comp continuous_swap⟩ (by
        rintro ⟨t,x⟩ (h|h|h)
        · exact edge t (.inl h) i x
        · exact edge t (.inr h) i x
        · exact (congrArg ((b t).hom.level i) h).trans ((b t).hom.level i).point_eq)
    refine ⟨ObjectProperty.homMk ⟨lev,?_⟩,loop_ext e⟩
    intro i t z
    induction z using Quot.ind with
    | mk p => exact (b p.1).hom.commute i t p.2

def nextStep (S : Step.{u} n) (T : Step.{u} (n+1)) : Step.{u} n :=
  let lp := fun X => Equiv.ofBijective _ (loopRep T X)
  let k := (lp S.B).symm (adjoint (S.B.obj.structureMap n) (pt S))
  { A := suspensionFunctor.obj T.B
    B := S.B
    map := k
    point := S.point
    naturalPoint := S.naturalPoint
    loop := lp
    naturalLoop := fun _ _ _ => rfl
    adj := by
      intro X f
      apply loop_ext
      intro t
      change f.hom.level (n+1) (asPath (lp S.B k) t) = _
      unfold k
      rw [Equiv.apply_symm_apply,pt_apply S]
      exact f.hom.commute n t (pt S) }

def adapted (G : Generators seq.{u} (𝟭 _)) : Generators seq.{u} (𝟭 _) :=
  let s := fun i => nextStep (G.lambda i) (G.lambda (i+1))
  let c := fun i => Classical.choice (cylinderExists LevelModel.both.1 (s i).map)
  ⟨G.levelJ,s,c,fun i m => Classical.choice (boxExists LevelModel.both.1 (c i).inc m)⟩

theorem goodRetract {X Y : Seq.{u}} (r : Retract X Y) (hy : good Y) : good X := by
  have : stableEquivalences.{u}.IsStableUnderRetracts := stableRetracts (𝟭 Seq.{u})
  exact CategoryTheory.MorphismProperty.of_retract (P := stableEquivalences)
    (kanAdjunction.unit.retractArrowApp r) hy

theorem goodZero (S : Step.{u} 0) : good S.B := by
  have hc : IsCGWH zeroSphere.{u} :=
    @plusCG.{u} (TopCat.of Unit) (inferInstanceAs (FirstCountableTopology Unit))
      (inferInstanceAs (T2Space Unit))
  let K : Spaces.Objects.{u} := ⟨_,hc⟩
  let X := Enriched.S K
  let f := (S.point X).symm north
  obtain ⟨b,hb⟩ := (pointBij (S.B.obj.stage 0)).2 (pt S)
  obtain ⟨g,hg⟩ := (seqZero K S.B).2 b
  have e : f ≫ g = 𝟙 S.B := by
    apply (S.point S.B).injective
    rw [S.naturalPoint,show S.point X f = north from (S.point X).apply_symm_apply _]
    exact (congrArg (fun k : BasedMap K.val (S.B.obj.stage 0) => k north) hg).trans hb
  apply goodRetract (show Retract S.B X from ⟨f,g,e⟩)
  intro j
  have := unitZero K
  change IsIso ((stableGroupFunctor j).map (kanAdjunction.unit.app (Enriched.S K)))
  infer_instance

set_option maxHeartbeats 700000 in
theorem goodPoints (G : Generators seq.{u} (𝟭 _)) (m : ℕ) : good (G.lambda m).B := by
  induction m with
  | zero => exact goodZero _
  | succ m ih =>
    apply (goodSusp _).mp
    let H := adapted G
    let i := (H.lambda m).map
    have hi : stableEquivalences i := lambdaStable (U := 𝟭 Seq.{u}) H (seqLeft H) m
    have hp : stableEquivalences (restriction.map (prolongFunctor.map i)) :=
      lambdaStable (U := restriction) (transport H) (orthLeft (transport H)) m
    have : stableEquivalences.{u}.HasTwoOutOfThreeProperty := stableTwo (𝟭 Seq.{u})
    change good (H.lambda m).A
    unfold good
    apply stableEquivalences.of_postcomp _ _ hp
    change stableEquivalences (kanAdjunction.unit.app _ ≫ (prolongFunctor ⋙ restriction).map i)
    rw [← kanAdjunction.unit.naturality i]
    exact stableEquivalences.comp_mem i _ hi ih

theorem isoInitial {X : Seq.{u}} (hx : IsInitial X) : IsIso (kanAdjunction.unit.app X) := by
  obtain ⟨f,hf⟩ := seqConcrete.zero X X
  have he : f = 𝟙 X := hx.hom_ext _ _
  subst f
  let g := kanAdjunction.unit.app X
  obtain ⟨r,hr⟩ := seqConcrete.zero (restrict (P X)) X
  have hr' : r ≫ g = 𝟙 _ := by
    apply seqConcrete.ext
    intro n x
    exact ((congrArg (g.hom.level n) (hr n x)).trans (g.hom.level n).point_eq).trans
      ((prolongZero (𝟙 X) hf n x).symm.trans (congrArg (fun k : P X ⟶ P X => k.level n x) (prolongFunctor.map_id X)))
  exact ⟨r,hx.hom_ext _ _,hr'⟩

theorem goodInitial {X : Seq.{u}} (hx : IsInitial X) : good X := by
  have := isoInitial hx
  intro j
  change IsIso ((stableGroupFunctor j).map (kanAdjunction.unit.app X))
  infer_instance

def unitCone {X Y : Seq.{u}} (i : X ⟶ Y) :
    (seqData i).obj ⟶ (seqData (restriction.map (prolongFunctor.map i))).obj :=
  (seqSquare (i := i) (j := restriction.map (prolongFunctor.map i))
    (f := kanAdjunction.unit.app X) (g := kanAdjunction.unit.app Y)
    (kanAdjunction.unit.naturality i)).map

theorem attach {X Y : Seq.{u}} (i : X ⟶ Y) (hx : good X)
    (hc : stableEquivalences (unitCone i)) : good Y :=
  middleStable (i := i.hom) (k := (restriction.map (prolongFunctor.map i)).hom)
    (kanAdjunction.unit.app X).hom (kanAdjunction.unit.app Y).hom
    (congrArg (fun f : X ⟶ restrict (P Y) => f.hom) (kanAdjunction.unit.naturality i)) hx hc

abbrev UP := prolongFunctor.{u} ⋙ restriction
abbrev η := kanAdjunction.{u}.unit
local instance : stableEquivalences.{u}.HasTwoOutOfThreeProperty := stableTwo (𝟭 Seq.{u})

section
variable {A B X Y : Seq.{u}} {i : A ⟶ B} {j : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y}

theorem squareWeak (sq : IsPushout i f g j) (hi : cof seq i) :
    stableEquivalences (seqSquare sq.w).map := by
  have := seqLimits.{u}
  obtain ⟨G⟩ := seqGenerators.{u}
  obtain ⟨b,hb,h₀,hh⟩ := liftTrack (U := 𝟭 Seq.{u}) seqConcrete seqPowers seqFree G hi (seqData i)
  exact JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence _
    (coneWeak seqConcrete seqPowers sq (seqSquare sq.w) b hb h₀ hh)

theorem orthSquareWeak (sq : IsPushout i f g j) (hi : cof seq i) :
    stableEquivalences (seqSquare (i := UP.map i) (j := UP.map j)
      (f := UP.map f) (g := UP.map g) (congrArg (fun r => restriction.map r) (sq.map prolongFunctor).w)).map := by
  have := orthLimits.{u}
  obtain ⟨G⟩ := orthGenerators.{u}
  obtain ⟨b,hb,h₀,hh⟩ := liftTrack (U := restriction) orthConcrete orthPowers orthFree G
    (quillen i hi).1 (orthData (prolongFunctor.map i))
  exact JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence _
    (coneWeak orthConcrete orthPowers (sq.map prolongFunctor)
      (orthSquare (sq.map prolongFunctor).w) b hb h₀ hh)

/-- Both horizontal maps on cones are level equivalences by homotopy extension.
This avoids requiring restriction to preserve cofibrations. -/
theorem conePush (sq : IsPushout i f g j) (hi : cof seq i) :
    stableEquivalences (unitCone i) ↔ stableEquivalences (unitCone j) := by
  let m := (seqSquare sq.w).map
  let k := (seqSquare (i := UP.map i) (j := UP.map j)
      (f := UP.map f) (g := UP.map g) (congrArg (fun r => restriction.map r) (sq.map prolongFunctor).w)).map
  have hm : stableEquivalences m := squareWeak sq hi
  have hk : stableEquivalences k := orthSquareWeak sq hi
  have e : unitCone i ≫ k = m ≫ unitCone j := by
    apply seqConcrete.ext
    intro n z
    refine Quot.inductionOn z ?_
    rintro (y|⟨t,x⟩)
    · exact congrArg (fun p : B ⟶ UP.obj Y =>
        coneInclusion ((UP.map j).hom.level n) (p.hom.level n y)) (η.naturality g).symm
    · exact congrArg (fun p : A ⟶ UP.obj X =>
        coneCylinder ((UP.map j).hom.level n) (t,p.hom.level n x)) (η.naturality f).symm
  exact ⟨fun h => stableEquivalences.of_precomp _ _ hm
    (e ▸ stableEquivalences.comp_mem _ _ h hk),
    fun h => stableEquivalences.of_postcomp _ _ hk
      (e.symm ▸ stableEquivalences.comp_mem _ _ hm h)⟩

theorem incWeak (hx : IsInitial X) (j : X ⟶ Y) :
    stableEquivalences (seqData j).inc := by
  obtain ⟨z,hz⟩ := seqConcrete.zero X X
  have ez : z = 𝟙 X := hx.hom_ext _ _
  subst z
  apply JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
  intro n
  let b := j.hom.level n
  have e (x : X.obj.stage n) : x = (X.obj.stage n).point := hz n x
  let r : C(mappingCone b, Y.obj.stage n) :=
    ⟨Quot.lift (Sum.elim id (fun _ => (Y.obj.stage n).point)) (by
      intro a c h
      cases h with
      | bottom x => exact (show b x = _ by rw [e x,b.point_eq]; rfl).symm
      | top | base => rfl),
      continuous_quot_lift _ (continuous_sum_dom.mpr ⟨continuous_id,continuous_const⟩)⟩
  apply JointTopology.Homotopy.HWeakLaws.ofHomotopyInverse
  refine ⟨r,?_,?_⟩
  · exact ContinuousMap.Homotopic.refl _
  · have h : (coneInclusion b).hom.comp r = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro x
      refine Quot.inductionOn x ?_
      rintro (y|⟨t,z⟩)
      · rfl
      · rw [e z]
        exact (coneCylinder_point b t).symm
    change ((coneInclusion b).hom.comp r).Homotopic (ContinuousMap.id _)
    rw [h]
end

theorem goodQuotient {A B X Y : Seq.{u}} {i : A ⟶ B} {f : A ⟶ X} {g : B ⟶ Y}
    {j : X ⟶ Y} (sq : IsPushout i f g j) (hi : cof seq i) (hx : IsInitial X)
    (hy : good Y) : stableEquivalences (unitCone i) := by
  apply (conePush sq hi).mpr
  have := isoInitial hx
  have h := incWeak (hx.ofIso (asIso (η.app X))) (UP.map j)
  apply stableEquivalences.of_precomp _ _ (incWeak hx j)
  have e : (seqData j).inc ≫ unitCone j = η.app Y ≫ (seqData (UP.map j)).inc := rfl
  rw [e]
  exact stableEquivalences.comp_mem _ _ hy h

theorem goodPush {A B X Y : Seq.{u}} {i : A ⟶ B} {f : A ⟶ X} {g : B ⟶ Y}
    {j : X ⟶ Y} (sq : IsPushout i f g j) (hi : cof seq i) (hx : good X)
    (h : stableEquivalences (unitCone i)) : good Y :=
  attach j hx ((conePush sq hi).mp h)

open P202Specs.Topology P202.Topology.DiskCylinder

/-- A free sphere at level m, presented by a disk with its boundary collapsed. -/
structure SphereRep (m d : ℕ) where
  obj : Seq.{u}
  ok : good obj
  gen : C(Disk d,obj.obj.stage m)
  bdry : ∀ x ∈ CubeBoundary d, gen x = (obj.obj.stage m).point
  ext : ∀ {X : Seq.{u}} {f g : obj ⟶ X},
    (∀ x, f.hom.level m (gen x) = g.hom.level m (gen x)) → f = g
  desc : ∀ (X : Seq.{u}) (b : C(Disk d,X.obj.stage m)),
    (∀ x ∈ CubeBoundary d, b x = (X.obj.stage m).point) →
    ∃ f : obj ⟶ X, ∀ x, f.hom.level m (gen x) = b x

variable {m d : ℕ}

def SphereRep.susp (R : SphereRep.{u} m d) : SphereRep.{u} m (d+1) where
  obj := suspensionFunctor.obj R.obj
  ok := (goodSusp _).mpr R.ok
  gen := ⟨fun x => suspMk _ (cubeSucc d x).2 (R.gen (cubeSucc d x).1),
    (continuous_suspMk _).comp ((cubeSucc d).continuous.snd.prodMk
      (R.gen.continuous.comp (cubeSucc d).continuous.fst))⟩
  bdry x hx := by
    rcases (cubeSucc_boundary d x).mp hx with h|h|h
    · exact suspMk_eq_point (.inr (.inr (R.bdry _ h)))
    · exact suspMk_eq_point (.inl h)
    · exact suspMk_eq_point (.inr (.inl h))
  ext := by
    intro X f g h
    apply seqConcrete.ext
    intro i z
    induction z using Quot.ind with
    | mk p =>
      have eq : suspTag R.obj p.1 ≫ f = suspTag R.obj p.1 ≫ g := by
        apply R.ext
        intro x
        have w := h ((cubeSucc d).symm (x,p.1))
        have eq (z : Disk (d+1)) : f.hom.level m (suspMk _ (cubeSucc d z).2 (R.gen (cubeSucc d z).1)) =
            g.hom.level m (suspMk _ (cubeSucc d z).2 (R.gen (cubeSucc d z).1)) := h z
        have hv := eq ((cubeSucc d).symm (x,p.1))
        rw [Homeomorph.apply_symm_apply] at hv
        exact hv
      exact congrArg (fun k : R.obj ⟶ X => k.hom.level i p.2) eq
  desc X b hb := by
    let W := seqPowers X I
    let y := curryK (A := X.obj.stage m) (K := I) (fun x t => b ((cubeSucc d).symm (x,t)))
      (b.continuous.comp (cubeSucc d).symm.continuous)
    let q : C(Disk d,W.obj.obj.stage m) := ⟨fun x => (W.coord m).symm (y x),(W.coord m).symm.continuous.comp y.continuous⟩
    have ev (t : I) (x : Disk d) : (W.ev t).hom.level m (q x) =
        b ((cubeSucc d).symm (x,t)) :=
      (W.eval t m _).trans (congrArg (fun z => value z t) ((W.coord m).apply_symm_apply (y x)))
    have rel (x : Disk d) (hx : x ∈ CubeBoundary d) :
        q x = (W.obj.obj.stage m).point := by
      apply (W.coord m).injective
      apply ContinuousMap.ext
      intro t
      exact (W.eval t m _).symm.trans ((ev t x).trans ((hb _ ((cubeSucc_boundary d _).mpr
        (by rw [Homeomorph.apply_symm_apply]; exact .inl hx))).trans
          (((W.ev t).hom.level m).point_eq.symm.trans (W.eval t m _))))
    obtain ⟨g,hg⟩ := R.desc W.obj q rel
    let l := fun t => g ≫ W.ev t
    have hl := evalFamily seqConcrete W g
    have e (t : I) (x : Disk d) : (l t).hom.level m (R.gen x) =
        b ((cubeSucc d).symm (x,t)) :=
      (congrArg ((W.ev t).hom.level m) (hg x)).trans (ev t x)
    have edge (t : I) (ht : t = 0 ∨ t = 1) (i : ℕ) (x : R.obj.obj.stage i) :
        (l t).hom.level i x = (X.obj.stage i).point := by
      obtain ⟨z,hz⟩ := seqConcrete.zero R.obj X
      have w : l t = z := R.ext (fun a => (e t a).trans
        ((hb _ ((cubeSucc_boundary d _).mpr (by rw [Homeomorph.apply_symm_apply]; exact .inr ht))).trans
          (hz m (R.gen a)).symm))
      rw [w]
      exact hz i x
    let lev (i : ℕ) : BasedMap (suspension (R.obj.obj.stage i)) (X.obj.stage i) :=
      suspDesc ⟨fun p => (l p.1).hom.level i p.2,(hl i).comp continuous_swap⟩ (by
        rintro ⟨t,x⟩ (h|h|h)
        · exact edge t (.inl h) i x
        · exact edge t (.inr h) i x
        · exact (congrArg ((l t).hom.level i) h).trans ((l t).hom.level i).point_eq)
    refine ⟨ObjectProperty.homMk ⟨lev,?_⟩,fun x => (e (cubeSucc d x).2 (cubeSucc d x).1).trans
      (congrArg b ((cubeSucc d).symm_apply_apply x))⟩
    intro i t z
    induction z using Quot.ind with
    | mk p => exact (l p.1).hom.commute i t p.2

theorem spheres (m d : ℕ) : Nonempty (SphereRep.{u} m d) := by
  induction d with
  | zero =>
    obtain ⟨G⟩ := seqGenerators.{u}
    let S := G.lambda m
    refine ⟨⟨S.B,goodPoints G m,ContinuousMap.const _ (pt S),?_,?_,?_⟩⟩
    · rintro x ⟨i,_⟩; exact Fin.elim0 i
    · exact fun h => points_inj S (h (fun _ => 0))
    · intro X b _
      let o : Disk 0 := fun _ => 0
      refine ⟨(S.point X).symm (b o),fun x => (pt_apply S _).symm.trans ?_⟩
      exact ((S.point X).apply_symm_apply _).trans (congrArg b (Subsingleton.elim o x))
  | succ d h => exact ⟨h.some.susp⟩

theorem fromInitial {Z X : Seq.{u}} (hz : IsInitial Z) (f : Z ⟶ X) (i : ℕ) (x : Z.obj.stage i) :
    f.hom.level i x = (X.obj.stage i).point := by
  obtain ⟨g,hg⟩ := seqConcrete.zero Z X
  rw [hz.hom_ext f g]
  exact hg i x

theorem cellQuotient (G : FreeTest seq.{u} m (bd d)) (R : SphereRep.{u} m d)
    {Z : Seq.{u}} (hz : IsInitial Z) (f : G.left.obj ⟶ Z) :
    ∃ g : G.right.obj ⟶ R.obj, IsPushout G.arrow f g (hz.to R.obj) := by
  obtain ⟨g,hg⟩ := (G.right.universal R.obj).2 R.gen
  change evalGen G.right g = _ at hg
  refine ⟨g,IsPushout.mk' ?_ ?_ ?_⟩
  · apply (G.left.universal _).1
    change evalGen G.left _ = evalGen G.left _
    rw [evalPre,hg,evalPost]
    exact ContinuousMap.ext fun x => (R.bdry x.val x.property).trans
      (fromInitial hz _ _ _).symm
  · intro T a b hab _
    apply R.ext
    intro x
    have h := congrArg (evalGen G.right) hab
    rw [evalPost,evalPost,hg] at h
    exact DFunLike.congr_fun h x
  · intro T a b hab
    have h := congrArg (evalGen G.left) hab
    rw [evalPre,evalPost] at h
    obtain ⟨l,hl⟩ := R.desc T (evalGen G.right a) (fun x hx =>
      (DFunLike.congr_fun h ⟨x,hx⟩).trans (fromInitial hz b m _))
    refine ⟨l,?_,hz.hom_ext _ _⟩
    apply (G.right.universal _).1
    change evalGen G.right _ = evalGen G.right _
    rw [evalPost,hg]
    exact ContinuousMap.ext hl

open StableConesSpec Topology
section Directed
variable {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    {D : J ⥤ Seq.{u}}

theorem goodUnion (c : Cocone D)
    (hc : ∀ n, Nonempty (CellUnion c n))
    (hd : ∀ n, Nonempty (CellUnion (UP.mapCocone c) n))
    (h : ∀ j, good (D.obj j)) : good c.pt := by
  intro k
  let F := stableGroupFunctor.{u} k
  let t : D ⋙ F ⟶ (D ⋙ UP) ⋙ F := Functor.whiskerRight (Functor.whiskerLeft D η) F
  have ht (j : J) : IsIso (t.app j) := h j k
  have : IsIso t := NatIso.isIso_of_isIso_app _
  let a := colimit.desc _ (F.mapCocone c)
  let b := colimit.desc _ (F.mapCocone (UP.mapCocone c))
  have ha : IsIso a := StableCones.unionComparison D c hc k
  have hb : IsIso b := StableCones.unionComparison _ _ hd k
  have e : a ≫ F.map (η.app c.pt) = colimMap t ≫ b := by
    apply colimit.hom_ext
    intro i
    dsimp only [a,b]
    rw [colimit.ι_desc_assoc,ι_colimMap_assoc,colimit.ι_desc]
    change F.map (c.ι.app i) ≫ _ = F.map (η.app (D.obj i)) ≫ F.map (UP.map (c.ι.app i))
    rw [← F.map_comp,← F.map_comp]
    exact congrArg F.map (η.naturality _)
  change IsIso (F.map (η.app c.pt))
  rw [← isIso_comp_left_iff a,e]
  infer_instance
end Directed

section Final
variable {C : Type (u+1)} [Category.{u} C] {E : Levels C}
  {J : Type u} [Category.{u} J] {D : J ⥤ C}

theorem finalOn (P : FinalLevels E D) (c : Cocone D) (hc : IsColimit c) :
    (∀ n (x : E.obj c.pt n), x = (E.obj c.pt n).point ∨ ∃ j y, E.map (c.ι.app j) n y = x) ∧
    ∀ n (S : Set (E.obj c.pt n)), (∀ j, IsClosed ((E.map (c.ι.app j) n).hom ⁻¹' S)) → IsClosed S := by
  let e := P.hc.coconePointUniqueUpToIso hc
  have w (j : J) : P.s.ι.app j ≫ e.hom = c.ι.app j :=
    P.hc.comp_coconePointUniqueUpToIso_hom hc j
  have r (n : ℕ) (x : E.obj c.pt n) : E.map e.hom n (E.map e.inv n x) = x := by
    change ((E.map e.hom n).comp (E.map e.inv n)) x = _
    rw [← E.comp,e.inv_hom_id,E.ident]
    rfl
  refine ⟨?_,?_⟩
  · intro n x
    rcases P.cover n (E.map e.inv n x) with h|⟨i,y,hy⟩
    · exact .inl ((r n x).symm.trans ((congrArg (E.map e.hom n) h).trans (E.map e.hom n).point_eq))
    · refine .inr ⟨i,y,?_⟩
      rw [← w,E.comp]
      exact (congrArg (E.map e.hom n) hy).trans (r n x)
  · intro n S hs
    have cl := P.closed n ((E.map e.hom n).hom ⁻¹' S) (fun j => by
      have h := hs j
      rw [← w,E.comp] at h
      exact h)
    convert cl.preimage (E.map e.inv n).hom.continuous using 1
    ext x
    simp only [Set.mem_preimage,r]
end Final

section Wedge
open CoproductsFromFiniteFiltered
variable {α : Type u}

theorem wedgeUnion {C : Type (u+1)} [Category.{u} C] (U : C ⥤ Seq.{u})
    (con : Concrete (underlying U))
    {F : Discrete α ⥤ C} (P : FinalLevels (underlying U) F)
    (c : Cocone F) (hc : IsColimit c)
    {D : Finset (Discrete α) ⥤ C} (s : Cocone D) (e : s.pt = c.pt)
    (split : ∀ i, ∃ r, s.ι.app i ≫ r = 𝟙 _)
    (fac : ∀ i : Discrete α, ∃ l : F.obj i ⟶ D.obj {i},
      l ≫ s.ι.app {i} ≫ eqToHom e = c.ι.app i)
    (n : ℕ) : Nonempty (CellUnion (U.mapCocone s) n) := by
  classical
  cases c with
  | mk T a =>
    dsimp at e
    subst T
    let c : Cocone F := ⟨s.pt,a⟩
    let V := (U.obj s.pt).obj.stage n
    let leg (i : Discrete α) := (U.map (a.app i)).hom.level n
    have sep (i k : Discrete α) {x y} (h : leg i x = leg k y)
        (hn : leg i x ≠ V.point) : i = k := by
      by_contra ne
      choose z hz using con.zero
      let b : Cocone F := ⟨s.pt,Discrete.natTrans (fun j => if j = i then a.app j else z _ _)⟩
      let r := hc.desc b
      have eq (j : Discrete α) (w : (U.obj (F.obj j)).obj.stage n) :
          (U.map r).hom.level n (leg j w) = (U.map (b.ι.app j)).hom.level n w := by
        have t := congrArg (fun p => (U.map p).hom.level n w) (hc.fac b j)
        rw [U.map_comp] at t
        exact t
      have hi : b.ι.app i = a.app i := ite_eq_left rfl
      have hk : b.ι.app k = z _ _ := ite_eq_right (Ne.symm ne)
      apply hn
      have q := (eq i x).symm.trans ((congrArg ((U.map r).hom.level n) h).trans (eq k y))
      rw [hi,hk] at q
      exact q.trans (hz _ _ n y)
    have cover (x : V) : ∃ l : Option (Discrete α),
        (l = none ∧ x = V.point) ∨ ∃ i y, l = some i ∧ leg i y = x ∧ x ≠ V.point := by
      by_cases h : x = V.point
      · exact ⟨none,.inl ⟨rfl,h⟩⟩
      obtain ⟨i,y,hy⟩ := ((finalOn P c hc).1 n x).resolve_left h
      exact ⟨some i,.inr ⟨i,y,rfl,hy,h⟩⟩
    choose label hl using cover
    refine ⟨⟨?_,Option (Discrete α),label,?_,?_⟩⟩
    · intro i
      obtain ⟨r,hr⟩ := split i
      apply IsEmbedding.of_comp ((U.map (s.ι.app i)).hom.level n).hom.continuous
        ((U.map r).hom.level n).hom.continuous
      have he : ((U.map r).hom.level n).hom ∘ ((U.map (s.ι.app i)).hom.level n).hom = id := by
        funext x
        have w := congrArg (fun f => (U.map f).hom.level n x) hr
        rw [U.map_comp,U.map_id] at w
        exact w
      rw [he]
      exact IsEmbedding.id
    · intro l
      refine ⟨l.elim ∅ (fun i => {i}),?_⟩
      intro x hx
      change label x = l at hx
      subst l
      rcases hl x with ⟨he,hx⟩|⟨i,y,he,rfl,_⟩
      · exact ⟨_,((U.map (s.ι.app _)).hom.level n).point_eq.trans hx.symm⟩
      · rw [he]
        obtain ⟨k,hk⟩ := fac i
        rw [eqToHom_refl,Category.comp_id] at hk
        refine ⟨(U.map k).hom.level n y,?_⟩
        have w := congrArg (fun p => (U.map p).hom.level n y) hk
        rw [U.map_comp] at w
        exact w
    · intro S hS
      apply (finalOn P c hc).2 n S
      intro i
      let b : Set (Option (Discrete α)) := {none,some i}
      have sub (x) : leg i x ∈ label ⁻¹' b := by
        change label (leg i x) ∈ b
        rcases hl (leg i x) with ⟨h,_⟩|⟨k,y,h,hy,hn⟩
        · rw [h]; exact .inl rfl
        · rw [h,← sep i k hy.symm hn]; exact .inr rfl
      exact (hS b ((Set.finite_singleton _).insert _)).preimage
        ((leg i).hom.continuous.subtype_mk sub)
end Wedge

open CategoryTheory.MorphismProperty CoproductsFromFiniteFiltered
section Coproduct
variable {α : Type u} {Z : Seq.{u}} (hz : IsInitial Z)
    [HasColimitsOfSize.{u,u} Seq.{u}]

theorem finiteGood (F : α → Seq.{u}) (hf : ∀ i, good (F i))
    (cf : ∀ i, cof seq (hz.to (F i))) (s : Finset α) :
    good (∐ fun j : s => F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply goodInitial
    apply IsInitial.ofUniqueHom (fun Y => (seqConcrete.zero _ Y).choose)
    intro Y f
    apply Sigma.hom_ext
    intro j
    exact False.elim (Finset.notMem_empty _ j.property)
  | @insert i s hi ih =>
    let A := fun j : s => F j
    let B := fun j : (insert i s : Finset α) => F j
    let l := Sigma.ι B ⟨i,Finset.mem_insert_self _ _⟩
    let r : (∐ A) ⟶ ∐ B := Sigma.desc (fun j =>
      Sigma.ι B ⟨j.val,Finset.mem_insert_of_mem j.property⟩)
    have sq : IsPushout (hz.to (F i)) (hz.to (∐ A)) l r := by
      apply IsPushout.mk' (hz.hom_ext _ _)
      · intro T a b he hr
        apply Sigma.hom_ext
        rintro ⟨j,hj⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact he
        · have h := congrArg (fun k => Sigma.ι A ⟨j,hj⟩ ≫ k) hr
          rw [← Category.assoc,← Category.assoc] at h
          dsimp only [r] at h
          rw [Sigma.ι_comp_desc] at h
          exact h
      · intro T a b _
        let t (j : (insert i s : Finset α)) : B j ⟶ T :=
          if h : j.val ∈ s then Sigma.ι A ⟨j,h⟩ ≫ b else
            eqToHom (congrArg F ((Finset.mem_insert.mp j.property).resolve_right h)) ≫ a
        refine ⟨Sigma.desc t,?_,?_⟩
        · unfold l
          rw [Sigma.ι_comp_desc]
          simp [t,hi]
        · apply Sigma.hom_ext
          intro j
          unfold r
          rw [← Category.assoc,Sigma.ι_comp_desc,Sigma.ι_comp_desc]
          simp [t,j.property]
    apply goodPush sq (cf i) ih
    exact goodQuotient (IsPushout.of_vert_isIso
      (show CommSq (hz.to (F i)) (𝟙 Z) (𝟙 (F i)) (hz.to (F i)) from ⟨hz.hom_ext _ _⟩))
      (cf i) hz (hf i)

theorem wedgeGood (F : α → Seq.{u}) (hf : ∀ i, good (F i))
    (cf : ∀ i, cof seq (hz.to (F i))) : good (∐ F) := by
  classical
  let c := colimit.cocone (Discrete.functor F)
  let s := finiteSubcoproductsCocone F
  have sp (i : Finset (Discrete α)) : ∃ r, s.ι.app i ≫ r = 𝟙 _ := by
    let A := fun j : i => F j.val.as
    choose z _ using seqConcrete.zero
    let r := Sigma.desc (f := F) (fun j => if h : Discrete.mk j ∈ i then
      Sigma.ι A ⟨Discrete.mk j,h⟩ else z _ (∐ A))
    refine ⟨r,?_⟩
    apply Sigma.hom_ext
    rintro ⟨⟨j⟩,hj⟩
    dsimp only [s,finiteSubcoproductsCocone,r]
    erw [← Category.assoc,Sigma.ι_comp_desc,Sigma.ι_comp_desc,Category.comp_id]
    exact dite_eq_left hj
  have fac (i : Discrete α) : ∃ l : F i.as ⟶ (liftToFinsetObj (Discrete.functor F)).obj {i},
      l ≫ s.ι.app {i} = c.ι.app i := by
    refine ⟨Sigma.ι (fun j : ({i} : Finset (Discrete α)) => F j.val.as) ⟨i,by simp⟩,?_⟩
    exact Sigma.ι_comp_desc _ _
  apply goodUnion s
  · apply wedgeUnion (𝟭 Seq.{u}) seqConcrete (seqFinal _) c (colimit.isColimit _) s rfl sp
    intro i
    obtain ⟨l,hl⟩ := fac i
    exact ⟨l,by erw [eqToHom_refl,Category.comp_id]; exact hl⟩
  · apply wedgeUnion restriction orthConcrete (orthFinal _) (prolongFunctor.mapCocone c)
      (isColimitOfPreserves prolongFunctor (colimit.isColimit _))
      (prolongFunctor.mapCocone s) rfl
    · intro i
      obtain ⟨r,hr⟩ := sp i
      exact ⟨prolongFunctor.map r,(prolongFunctor.map_comp _ _).symm.trans
        ((congrArg prolongFunctor.map hr).trans (prolongFunctor.map_id _))⟩
    · intro i
      obtain ⟨l,hl⟩ := fac i
      refine ⟨prolongFunctor.map l,?_⟩
      erw [eqToHom_refl,Category.comp_id]
      exact (prolongFunctor.map_comp _ _).symm.trans (congrArg prolongFunctor.map hl)
  · exact fun i => finiteGood hz (fun j : Discrete α => F j.as)
      (fun j => hf j.as) (fun j => cf j.as) i
end Coproduct

section Cells
variable {G : System seq.{u} bd}

theorem generatorsCof (G : System seq.{u} bd) : gens G ≤ cof seq := by
  unfold cof
  rw [← bdRight seqConcrete.cg G]
  exact le_llp_rlp _

theorem sumCof (G : System seq.{u} bd) : coproducts.{u} (gens G) ≤ cof seq := by
  unfold cof
  rw [← bdRight seqConcrete.cg G]
  exact coproducts_le_llp_rlp _

theorem compCof (G : System seq.{u} bd) :
    (coproducts.{u} (gens G)).pushouts ≤ cof seq :=
  by unfold cof; exact pushouts_le_iff.mpr (sumCof G)

theorem oneCell {Z A B : Seq.{u}} (hz : IsInitial Z)
    {i : A ⟶ B} (hi : gens G i) (f : A ⟶ Z) :
    ∃ (Q : Seq.{u}) (p : B ⟶ Q), IsPushout i f p (hz.to Q) ∧ good Q ∧ cof seq (hz.to Q) := by
  have hc := generatorsCof G i hi
  obtain ⟨⟨m,d⟩⟩ := hi
  obtain ⟨R⟩ := spheres.{u} m d
  obtain ⟨p,sq⟩ := cellQuotient (G m d) R hz f
  exact ⟨_,p,sq,R.ok,of_isPushout (P := (fib seq ⊓ weak seq).llp) sq.flip hc⟩

theorem sumCone [HasColimitsOfSize.{u,u} Seq.{u}] {A B : Seq.{u}}
    {i : A ⟶ B} (hi : coproducts.{u} (gens G) i) : stableEquivalences (unitCone i) := by
  have hc := sumCof G i hi
  obtain ⟨α,h⟩ := (coproducts_iff _ _).mp hi
  obtain ⟨D,E,c,d,sc,sd,t,ht⟩ := h
  let Z := ⊥_ Seq.{u}
  let hz : IsInitial Z := initialIsInitial
  obtain ⟨f,_⟩ := seqConcrete.zero c.pt Z
  choose Q p sq ok co using fun j : Discrete α => oneCell hz (ht j) (c.ι.app j ≫ f)
  let u := sc.desc (Cocone.mk _ (t ≫ d.ι))
  have w (j : Discrete α) : c.ι.app j ≫ u = t.app j ≫ d.ι.app j := sc.fac _ _
  let q := fun j : α => Q (Discrete.mk j)
  let b : Cocone E := ⟨∐ q, Discrete.natTrans (fun j => p j ≫ Sigma.ι q j.as)⟩
  let g := sd.desc b
  have v (j : Discrete α) : d.ι.app j ≫ g = p j ≫ Sigma.ι q j.as := sd.fac b j
  apply goodQuotient (i := u) (f := f) (g := g) (j := hz.to _) _ hc hz
    (wedgeGood hz q (fun j => ok _) (fun j => co _))
  apply IsPushout.mk'
  · apply sc.hom_ext
    intro j
    rw [← Category.assoc,w,Category.assoc,v,← Category.assoc,(sq j).w,Category.assoc,
      hz.hom_ext (hz.to (Q j) ≫ _) (hz.to _),Category.assoc]
  · intro T a a' e _
    apply Sigma.hom_ext
    intro j
    let k := Discrete.mk j
    apply (sq k).hom_ext
    · rw [← Category.assoc,← Category.assoc,← v k,Category.assoc,Category.assoc,e]
    · exact hz.hom_ext _ _
  · intro T a z h
    have comm (j : Discrete α) : t.app j ≫ d.ι.app j ≫ a = (c.ι.app j ≫ f) ≫ z := by
      rw [← Category.assoc,← w,Category.assoc,h,Category.assoc]
    let l := Sigma.desc (f := q) (fun j => (sq (Discrete.mk j)).desc _ _ (comm _))
    refine ⟨l,sd.hom_ext ?_,hz.hom_ext _ _⟩
    rintro ⟨j⟩
    rw [← Category.assoc,v,Category.assoc]
    unfold l
    rw [Sigma.ι_comp_desc]
    exact (sq _).inl_desc _ _ _
end Cells

section Tower
attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

abbrev Stages := Cardinal.aleph0.{u}.ord.ToType

def orderStages : ℕ ≃o Stages.{u} :=
  ULift.orderIso.{u}.symm.trans
    (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))

theorem towerUnion {C : Type (u+1)} [Category.{u} C] (U : C ⥤ Seq.{u})
    (con : Concrete (underlying U)) (W : Powers (underlying U)) (t : ConeTargets (underlying U))
    {D : Stages.{u} ⥤ C} (P : FinalLevels (underlying U) D)
    (c : Cocone D) (hc : IsColimit c) (hi : ∀ j, cof (underlying U) (c.ι.app j))
    (n : ℕ) : Nonempty (CellUnion (U.mapCocone c) n) := by
  classical
  let E := underlying U
  let e := orderStages.{u}
  let V (i : ℕ) := Set.range (E.map (c.ι.app (e i)) n).hom
  have cover (x : E.obj c.pt n) : ∃ i, x ∈ V i := by
    rcases (finalOn P c hc).1 n x with h|⟨j,y,h⟩
    · exact ⟨0,_,(E.map (c.ι.app (e 0)) n).point_eq.trans h.symm⟩
    · obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,y,h⟩
  let label (x : E.obj c.pt n) : Stages.{u} := e (Nat.find (cover x))
  refine ⟨⟨fun j => cofEmbedding con W t _ (hi j) n,Stages.{u},label,?_,?_⟩⟩
  · intro i
    refine ⟨i,?_⟩
    intro x h
    change label x = i at h
    subst i
    exact Nat.find_spec (cover x)
  · intro S hS
    apply (finalOn P c hc).2 n S
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    let a := E.map (c.ι.app (e i)) n
    have sub (x) : a x ∈ label ⁻¹' (e '' Set.Iic i) :=
      ⟨_,Nat.find_min' (cover (a x)) (show a x ∈ V i from ⟨x,rfl⟩),rfl⟩
    exact (hS _ ((Set.finite_Iic i).image e)).preimage (a.hom.continuous.subtype_mk sub)

theorem towerGood [HasColimitsOfSize.{u,u} Seq.{u}] (G : System seq.{u} bd)
    {Z Y : Seq.{u}} (hz : IsInitial Z) {i : Z ⟶ Y}
    (T : (coproducts.{u} (gens G)).pushouts.TransfiniteCompositionOfShape Stages.{u} i) :
    good Y := by
  let c := Cocone.mk Y T.incl
  have mem (j : Stages.{u}) : cof seq (c.ι.app j) := by
    change (fib seq ⊓ weak seq).llp (T.incl.app j)
    exact (T.ofLE (show (coproducts.{u} (gens G)).pushouts ≤ (fib seq ⊓ weak seq).llp from
      compCof G)).mem_incl_app j
  apply goodUnion c
  · exact towerUnion (𝟭 _) seqConcrete seqPowers seqTargets (seqFinal T.F) c T.isColimit mem
  · exact towerUnion restriction orthConcrete orthPowers orthTargets
      (orthFinal (T.F ⋙ prolongFunctor)) (prolongFunctor.mapCocone c)
      (isColimitOfPreserves prolongFunctor T.isColimit) (fun j => (quillen _ (mem j)).1)
  · intro j
    obtain ⟨k,rfl⟩ := orderStages.surjective j
    induction k with
    | zero =>
      rw [show orderStages.{u} 0 = ⊥ from orderStages.map_bot]
      exact goodInitial (hz.ofIso T.isoBot.symm)
    | succ k ih =>
      rw [show orderStages.{u} k.succ = Order.succ (orderStages k)
        from orderStages.map_succ k]
      have hn : ¬ IsMax (orderStages.{u} k) :=
        not_isMax_of_lt (orderStages.strictMono (Nat.lt_succ_self k))
      obtain ⟨A,B,p,f,g,hp,sq⟩ := T.map_mem (orderStages k) hn
      exact goodPush sq.flip (sumCof G _ hp) ih (sumCone hp)

/-- The countable cardinal suffices. This retains the shape information
needed for the comparison of stable groups at the limit stage. -/
theorem countable [HasColimitsOfSize.{u,u} Seq.{u}] (G : System seq.{u} bd) :
    (gens G).IsCardinalForSmallObjectArgument Cardinal.aleph0.{u} := by
  refine { isSmall := isSmall_ofHoms _, preservesColimit := ?_ }
  rintro A B X Y i ⟨⟨m,d⟩⟩ f hf
  have le : (coproducts.{u} (ofHoms (gens G).homFamily)).pushouts ≤
      (fib seq ⊓ weak seq).llp := by
    rw [ofHoms_homFamily]
    exact compCof G
  let T := (hf.transfiniteCompositionOfShape (gens G).homFamily).ofLE le
  let c : Cocone hf.F := Cocone.mk _ hf.incl
  have cl := finalOn (seqFinal hf.F) c hf.isColimit
  let P : FinalLevels seq hf.F := ⟨c,hf.isColimit,cl.1,cl.2⟩
  exact preserveTower seqConcrete seqPowers seqTargets orderStages P
    (fun j => T.mem_incl_app j) (G m d).left

theorem unitStable (X : Seq.{u}) (h : QuillenSpec.cofibrant X) : good X := by
  obtain ⟨Z,⟨hz⟩,i,hi⟩ := h
  have := seqColimits.{u}
  let G := boundaries seqFree.{u}
  have := countable G
  let p := SmallObject.πObj (gens G) Cardinal.aleph0.{u} i
  let a := SmallObject.ιObj (gens G) Cardinal.aleph0.{u} i
  have hp : (gens G).rlp p := SmallObject.rlp_πObj _ _ _
  rw [bdRight seqConcrete.cg] at hp
  have := hi p hp
  have sq : CommSq a i p (𝟙 X) :=
    ⟨(SmallObject.ιObj_πObj _ _ _).trans (Category.comp_id i).symm⟩
  obtain ⟨T⟩ := SmallObject.transfiniteCompositionsOfShape_ιObj (gens G) Cardinal.aleph0.{u} i
  exact goodRetract ⟨sq.lift,p,sq.fac_right⟩ (towerGood G hz T)

end Tower

/-- In particular, the unit followed by restriction of any stable fibrant
replacement is a stable group isomorphism. -/
theorem derivedUnit {X : Seq.{u}} (hx : QuillenSpec.cofibrant X)
    {Y : OrthogonalSpectrum.{u}} (r : prolongFunctor.obj X ⟶ Y) (hr : stable restriction r) :
    stableEquivalences (kanAdjunction.unit.app X ≫ restriction.map r) :=
  stableEquivalences.comp_mem _ _ (unitStable X hx) hr

theorem comparison : QuillenSpec.comparison.{u} := finish unitStable

end IndexGeometry.TOP05.Quillen
