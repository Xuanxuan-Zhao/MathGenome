import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomDoubleShift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomPlaneQuotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomPlaneSection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PageProducts
import Mathlib.LinearAlgebra.Finsupp.Pi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedCapLayers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomContinuity
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open P202Specs.SingularChains P202Specs.AlexanderWhitney P202Specs.EilenbergZilber
open JointTopology.Bundles
namespace IndexGeometry.TOP05.OrientedThomRealization
open ThomHomologySpec ThomLevels ThomHomology OrientedThomRealizationSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open private homStable from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexProjective

section Integral
variable {A : Utower} {R : ThomRingSpec.Ring A} {t : Tables A}
  {i j k l : ℕ} {X Y : TopCat.{0}}

/-- A lift in ordinary homology. Primitivity follows from the basis coordinate
once the source has cyclic top group. -/
def Hits (t : Tables A) (hi : 0 < i) (a : ThomHomologySpec.Mono i k)
    (f : X ⟶ T A i) : Prop :=
  ∃ x : HZ X (deg i k), pushZ f x = t i k hi a

lemma reindex {m n : ℕ} (h : m = n) (f : X ⟶ Y) (x : HZ X m) (y : HZ Y n)
    (e : HEq (pushZ f x) y) : ∃ z : HZ X n, pushZ f z = y := by
  subst n
  exact ⟨x,eq_of_heq e⟩

lemma Hits.generator (c : RankOneSpec.Coordinate A R) {u}
    (hg : generators A R c u t) (i : ℕ) :
    Hits t (by decide : 0 < 1) (oneWord i)
      (inclStage i ≫ TopCat.ofHom (⟨c.h,c.h.continuous⟩ : C(RankOneSpec.P,A.level 1))) := by
  obtain ⟨⟨μ⟩,⟨S⟩,_⟩ := ComplexProjective.calculation
  obtain ⟨y,_,a,_,ha⟩ := hg μ i
  rw [oneWord_unique i a] at ha
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (by have := homStable S (i+1) (2*(i+1)) le_rfl
        exact (inferInstance : Epi ((homologyFunctor ℤ ℤ (2*(i+1) : ℕ)).map (inclStage i)))) y
  apply reindex (m := 2*(i+1)) (by unfold deg; omega) _ z
  unfold pushZ
  rw [Functor.map_comp,ConcreteCategory.comp_apply]
  exact ha

lemma Hits.fiber {c : RankOneSpec.Coordinate A R} {e g}
    (h : fiberClass A R c t e g) :
    Hits t (by decide : 0 < 1) (oneWord 0) (unitMap R e) := by
  obtain ⟨a,_,ha⟩ := h.2.2.2
  rw [oneWord_unique 0 a] at ha
  exact ⟨g,ha⟩

lemma Hits.mul [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (hb : blocks A R t) {hi : 0 < i} {hj : 0 < j}
    {a : ThomHomologySpec.Mono i k} {b : ThomHomologySpec.Mono j l}
    {f : X ⟶ T A i} {g : Y ⟶ T A j} (hf : Hits t hi a f) (hg : Hits t hj b g)
    (w : ThomHomologySpec.Mono (i+j) (k+l)) (hw : w.val = a.val + b.val) :
    Hits t (Nat.add_pos_left hi j) w (blockMap R f g) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  obtain ⟨v,hv,hp⟩ := hb i j k l hi hj a b
  have : v = w := Subtype.ext (hv.trans hw.symm)
  subst v
  rw [← hx,← hy] at hp
  exact reindex (by unfold deg; omega) _ (crossZ x y) _ (block_push R f g x y _ hp)

lemma Hits.pad {d : StructureMaps A} {e g} (hp : presentation A R t d e g)
    {hi : 0 < i} {a : ThomHomologySpec.Mono i k} {f : X ⟶ T A i}
    (hf : Hits t hi a f) (w : ThomHomologySpec.Mono (i+1) k) (hw : w.val = a.val) :
    ∃ q : C(LineSpaces.CP × A.level i, suspension (suspension (A.level i))),
      quotientChart e (A.level i) q ∧
      Hits t (Nat.succ_pos i) w (productMap (𝟙 ThomHomologySpec.Plane) f ≫
        TopCat.ofHom q ≫ TopCat.ofHom (d i).hom) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨_,_,_,tr,_⟩ := hp
  obtain ⟨u,⟨q,hq,hu⟩,hv,_⟩ := tr i k hi
  obtain ⟨v,h,hv⟩ := hv a
  have : v = w := Subtype.ext (h.trans hw.symm)
  subst v
  refine ⟨q,hq,?_⟩
  apply reindex (m := 2 + deg i k) (by unfold deg; omega) _
    (crossZ (X := ThomHomologySpec.Plane) (n := 2) g x)
  unfold pushZ
  rw [Functor.map_comp,ConcreteCategory.comp_apply,cross_natural,CategoryTheory.Functor.map_id,
    ModuleCat.id_apply,Functor.map_comp,ConcreteCategory.comp_apply]
  rw [← hv,← hx]
  exact hu _

lemma Hits.primitive {hi : 0 < i} {a : ThomHomologySpec.Mono i k} {f : X ⟶ T A i}
    (hf : Hits t hi a f) (cyclic : HZ X (deg i k) ≃ₗ[ℤ] ℤ) :
    ∃ e : ℤ ≃+ HZ X (deg i k), pushZ f (e 1) = t i k hi a := by
  classical
  obtain ⟨x,hx⟩ := hf
  let l := ((t i k hi).coord a).comp ((homologyFunctor ℤ ℤ (deg i k : ℤ)).map f).hom
  have hl : l x = 1 := by
    change (t i k hi).coord a (pushZ f x) = 1
    rw [hx]
    simp
  obtain ⟨e,he⟩ := primitiveEquiv cyclic l x hl
  exact ⟨e.toAddEquiv,by change pushZ f (e 1) = _; rw [he,hx]⟩

end Integral

section Comparison
open ThomSpectra OrientedBasisSpec OrthogonalSpec OrientedThomContinuitySpec
open Cohomology ExactSpec
open OrientedCapLayers (twist freeComparison freeComparison_nat)
open OrientedCapLayers.Words (susp bring bring_nat)
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  (T : Charts B G W) {E : H} {U : Homology.Theory.{0}}

lemma twistEquiv (G : Grading) (i : ℕ) (n m : ℤ) (h : m = n + 2*(i : ℤ)) :
    ∃ e : ∀ Z : H, OrientedBasisSpec.pi G Z m ≃+ OrientedBasisSpec.pi G ((twist G i).obj Z) n,
      ∀ {X Y : H} (f : X ⟶ Y) a, e Y ((G.pi m).map f a) =
        (G.pi n).map ((twist G i).map f) (e X a) := by
  induction i generalizing m with
  | zero =>
    have : m = n := by omega
    rw [this]
    exact ⟨fun _ => AddEquiv.refl _,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨e,he⟩ := ih (m + -2) (by omega)
    obtain ⟨t,ht⟩ := OrientedCapLayers.shiftOnce G m
    refine ⟨fun Z => (t Z).trans (e _),?_⟩
    intro X Y f a
    have nat : t Y ((G.pi m).map f a) =
        (G.pi (m + -2)).map (f ▷ G.S (-2)) (t X a) := by
      apply (G.rep _ _).injective
      rw [ht,G.natural,G.natural,ht,comp_whiskerRight,Category.assoc]
    rw [AddEquiv.trans_apply,nat]
    exact he (f ▷ G.S (-2)) (t X a)

abbrev shifted (i : ℕ) (P : CofibrantObject C) := (susp T.N.F i).obj P

/-- A common natural coordinate system for the whole space and the
quotient. The degree shift is absorbed by strict tensor powers of N. -/
theorem shiftedComparison (h : Represented B G E U) (i : ℕ) (n : ℤ) :
    ∃ t : ∀ (K : CW.{0}) (P : Free 0 K.val),
      U.H (OrientedThomContinuitySpec.shift i n) K ≃+
        OrientedBasisSpec.pi G (E ⊗ D.obj (shifted T i P.F)) n,
      ∀ {K J : CW.{0}} (P : Free 0 K.val) (R : Free 0 J.val)
        (f : BasedMap K.val J.val) (v : P.F ⟶ R.F),
      (∀ z, (show Map _ _ from v.hom).level 0 (P.gen z) = R.gen (f z)) →
      ∀ a, t J R (U.push _ f a) =
        (G.pi n).map (E ◁ D.map ((susp T.N.F i).map v)) (t K P a) := by
  obtain ⟨u,hu⟩ := h
  let m := OrientedThomContinuitySpec.shift i n
  obtain ⟨e,he⟩ := twistEquiv G i n m rfl
  let b (K : CW.{0}) (P : Free 0 K.val) : U.H m K ≃+ OrientedBasisSpec.pi G (E ⊗ D.obj P.F) m :=
    (u m K).trans (((tensorLeft E ⋙ G.pi m).mapIso
      (freeComparison B K P)).addCommGroupIsoToAddEquiv)
  refine ⟨fun K P => ((b K P).trans (e _)).trans
    (((G.pi n).mapIso (bring T i E P.F)).addCommGroupIsoToAddEquiv),?_⟩
  intro K J P R f v hv a
  have nat : b J R (U.push m f a) = (G.pi m).map (E ◁ D.map v) (b K P a) := by
    unfold b
    rw [AddEquiv.trans_apply,hu,AddEquiv.trans_apply]
    let F := tensorLeft E ⋙ G.pi m
    have eq := congrArg F.map (freeComparison_nat B P R f v.hom hv)
    rw [F.map_comp,F.map_comp] at eq
    exact ConcreteCategory.congr_hom eq (u m K a)
  simp only [AddEquiv.trans_apply]
  erw [nat,he]
  have eq := congrArg (G.pi n).map (bring_nat T i E v)
  rw [Functor.map_comp,Functor.map_comp] at eq
  exact ConcreteCategory.congr_hom eq (e _ (b K P a))

end Comparison
section Reduction
open Cohomology OrientedThomContinuitySpec Topology
open scoped unitInterval

def forget (X : BasedSpace.{0}) : BasedMap (Spaces.plus X.space) X :=
  ⟨⟨Sum.elim id (fun _ => X.point),continuous_id.sumElim continuous_const⟩,rfl⟩

abbrev mark (X : BasedSpace.{0}) :=
  TheoriesSpec.plusMap (A := pointSpace) (X := X.space) (ContinuousMap.const _ X.point)

open P202.WedgeHomology in
lemma vertexCone (X : CW.{0}) (b : Plus X.val.space) (p : Plus pointSpace) :
    ∃ D : ConeModel (A := obj p) (X := obj b) (mark X.val) X,
      D.fromCone.comp (coneInclusion (mark X.val)) = forget X.val := by
  let i := mark X.val
  let q := forget X.val
  have quot : IsQuotientMap q := by
    apply isQuotientMap_iff_isClosed.mpr
    refine ⟨fun x => ⟨.inl x,rfl⟩,fun S => ⟨fun hs => hs.preimage q.hom.continuous,fun hs => ?_⟩⟩
    exact hs.preimage (continuous_inl (X := X.val) (Y := PUnit))
  have ker : ∀ x y, q x = q y → x = y ∨ x ∈ Set.range i ∧ y ∈ Set.range i := by
    rintro (x|⟨⟩) (y|⟨⟩) e
    · exact Or.inl (congrArg Sum.inl (show x = y from e))
    · exact Or.inr ⟨⟨.inl .unit,congrArg Sum.inl (show X.val.point = x from e.symm)⟩,⟨.inr .unit,rfl⟩⟩
    · exact Or.inr ⟨⟨.inr .unit,rfl⟩,⟨.inl .unit,congrArg Sum.inl (show X.val.point = y from e)⟩⟩
    · exact Or.inl rfl
  let c := X.property.2.some
  let := c.val
  let Z : P202Specs.WedgeHomology.BasedSpace := ⟨X.val.space,X.val.point⟩
  let B := vertexSubcomplex Z c.property
  have hb : B.carrier = {X.val.point} := vertexSubcomplex_carrier Z c.property
  let f : C(X.val,mappingCone i) := ⟨fun x => coneInclusion i (.inl x),
    (coneInclusion i).hom.continuous.comp continuous_inl⟩
  let g : C(B,mappingCone i) := ContinuousMap.const _ (mappingCone i).point
  let H : (f.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion B)).Homotopy g := {
    toFun := fun z => coneCylinder i (z.1,.inl .unit)
    continuous_toFun := (coneCylinder i).continuous.comp (continuous_fst.prodMk continuous_const)
    map_zero_left := fun x => (coneCylinder_zero i _).trans
      (congrArg f (show X.val.point = x.val from (show x.val = X.val.point from hb.le x.property).symm))
    map_one_left := fun _ => coneCylinder_one i _ }
  obtain ⟨_,G,hG⟩ := P202.Topology.cwHomotopyExtensionSelf X.val (mappingCone i) B f g H
  let a : C(X.val,C(I,mappingCone i)) :=
    ContinuousMap.curry ⟨fun z => G z.swap,G.continuous.comp continuous_swap⟩
  let k : C((obj b).val,C(I,mappingCone i)) :=
    ⟨Sum.elim a (fun _ => ContinuousMap.const _ (mappingCone i).point),
      a.continuous.sumElim continuous_const⟩
  let L : C(I × (obj b).val,mappingCone i) :=
    ⟨fun z => k z.2 z.1,(k.continuous.comp continuous_snd).eval continuous_fst⟩
  obtain ⟨D,hd,_⟩ := Incidence.quotientCone (A := obj p) (X := obj b) (Y := X)
    i q quot ker (by rintro (x|x) <;> rfl) L
    (by rintro (x|⟨⟩); exact G.apply_zero x; exact (coneInclusion i).point_eq.symm)
    (by
      rintro s (⟨⟩|⟨⟩)
      · exact hG s ⟨X.val.point,hb.symm ▸ Set.mem_singleton _⟩
      · exact (coneCylinder_point i s).symm)
  exact ⟨D,BasedMap.ext hd⟩

lemma reducedExact (U : Homology.Theory.{0}) (X : CW.{0}) (b : Plus X.val.space)
    (p : Plus pointSpace) (n : ℤ) :
    let q := U.push n (X := obj b) (Y := X) (forget X.val)
    Function.Surjective q ∧
      q.ker = (send U n p b (ContinuousMap.const _ X.val.point)).range := by
  obtain ⟨D,hd⟩ := vertexCone X b p
  dsimp only
  constructor
  · obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
    obtain ⟨_,h₁,h₂⟩ := U.cofiber m (A := obj p) (X := obj b) (C := X) (mark X.val) D (Incidence.suspObj (obj p))
    rw [hd] at h₁
    let r := TheoriesSpec.plusMap (A := X.val.space) (X := pointSpace)
      (ContinuousMap.const _ PUnit.unit)
    have ret : r.comp (mark X.val) = BasedMap.id (obj p).val := by
      apply BasedMap.ext
      rintro (⟨⟩|⟨⟩) <;> rfl
    have inj : Function.Injective (U.push m (X := obj p) (Y := obj b) (mark X.val)) := by
      apply Function.LeftInverse.injective (g := U.push m (X := obj b) (Y := obj p) r)
      intro x
      rw [← AddMonoidHom.comp_apply,← U.composition,ret,U.identity]
      rfl
    intro y
    apply (h₁ y).mp
    apply inj
    rw [map_zero]
    exact (h₂ _).mpr ⟨y,rfl⟩
  · have h := (U.cofiber n (A := obj p) (X := obj b) (C := X) (mark X.val) D (Incidence.suspObj (obj p))).1
    rw [hd] at h
    exact AddSubgroup.ext fun x => h x

end Reduction
section FreeShift
open ThomSpectra OrientedBasisSpec OrthogonalSpec OrientedThomContinuitySpec Cohomology
open OrientedCapLayers.Words (susp vec len eval pair tensor_iso smash_unit)
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  (T : Charts B G W)

lemma freeAtLevel (B : Presentation) (K : CW.{0}) (n : ℕ) : Nonempty (Free n K.val) := by
  obtain ⟨w,c,z,hz⟩ := K.property.2.some
  let F : U := ⟨⟨fun _ => K.val,fun _ => ⟨ContinuousMap.const _ K.val.point,rfl⟩⟩,
    fun _ => K.property.1⟩
  have hv : HasVertex K.val := by
    refine ⟨w,c,?_⟩
    ext a
    constructor
    · rintro ⟨y,rfl⟩
      rw [Subsingleton.elim y z]
      exact hz
    · rintro rfl
      exact ⟨z,hz⟩
  obtain ⟨g⟩ := generatorExists (E := F) (n := n) hv B.cof
  exact ⟨⟨g.F,(g.compare.hom.level n).comp g.gen,g.orthFree⟩⟩

lemma len_eq (i a : ℕ) : len i a = a + 2*i := by
  induction i generalizing a with
  | zero => simp [len]
  | succ i ih => rw [len,ih]; omega

lemma shiftedFree (K : CW.{0}) (i a : ℕ) (P : Free a K.val) (R : Free (len i a) K.val) :
    ∃ e : shifted T i P.F ≅ R.F, ∀ z, eval e.hom (len i a)
      (vec B (OrientedCapLayers.Words.mark T) i P.F a (P.gen z)) = R.gen z := by
  induction i generalizing a with
  | zero =>
    change Free a K.val at R
    obtain ⟨f,hf⟩ := (P.universal R.F.obj R.gen).exists
    obtain ⟨g,hg⟩ := (R.universal P.F.obj P.gen).exists
    have fg : f ≫ g = 𝟙 _ := by
      apply (P.universal _ P.gen).unique _ (fun _ => rfl)
      exact fun z => (congrArg ((show Map _ _ from g).level a) (hf z)).trans (hg z)
    have gf : g ≫ f = 𝟙 _ := by
      apply (R.universal _ R.gen).unique _ (fun _ => rfl)
      exact fun z => (congrArg ((show Map _ _ from f).level a) (hg z)).trans (hf z)
    exact ⟨⟨ObjectProperty.homMk f,ObjectProperty.homMk g,
      by apply ObjectProperty.hom_ext; exact fg,by apply ObjectProperty.hom_ext; exact gf⟩,hf⟩
  | succ i ih =>
    obtain ⟨L⟩ := freeAtLevel B K (a+2)
    obtain ⟨h,h0,he⟩ := smash_unit K.val K.property.1
    obtain ⟨v,hv⟩ := tensor_iso B K.property.1 Incidence.pointObj.1 P T.N L h h0
    obtain ⟨w,hw⟩ := ih (a+2) L R
    refine ⟨(susp T.N.F i).mapIso v ≪≫ w,fun z => ?_⟩
    have eq : eval v.hom (a+2) (pair B P.F T.N.F a 2 (P.gen z)
        (OrientedCapLayers.Words.mark T)) = L.gen z :=
      (hv z (.inl .unit)).trans (congrArg L.gen (he z))
    change eval w.hom _ (eval ((susp T.N.F i).map v.hom) _
      (vec B (OrientedCapLayers.Words.mark T) i (P.F ⊗ T.N.F) (a+2)
        (pair B P.F T.N.F a 2 (P.gen z) (OrientedCapLayers.Words.mark T)))) = _
    rw [OrientedCapLayers.Words.vec_natural,eq,hw]
    rfl

end FreeShift

section Points
open scoped OnePoint unitInterval
open JointTopology.Bundles.Frames JointTopology.Bundles.Grass Topology
lemma realPath : ∃ x : ℝ, Joined (∞ : OnePoint ℝ) (OnePoint.some x) := by
  obtain ⟨e,he,ee⟩ := lineFormulaTheorem Unit
  let k := (Homeomorph.prodUnique ℝ Unit).onePointCongr
  let f := fun t => k (e (suspMk (compactify Unit) t (OnePoint.some ())))
  have hf : Continuous f := k.continuous.comp (e.continuous.comp
    ((continuous_suspMk _).comp (continuous_id.prodMk continuous_const)))
  let t : I := ⟨1/2,by constructor <;> norm_num⟩
  have ht : t ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [t] at this
  have hu : t ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [t] at this
  have ht0 : Joined (0 : I) t := ⟨⟨⟨fun u => u*t,continuous_id.mul continuous_const⟩,zero_mul _,one_mul _⟩⟩
  have h := ht0.map hf
  unfold f at h
  rw [suspMk_eq_point (X := compactify Unit) (x := OnePoint.some ()) (Or.inl rfl),
    he,ee t ht hu] at h
  exact ⟨chart t,h⟩

lemma levelJoined (A : Utower) {i : ℕ} (hi : 0 < i) (x : A.level i) :
    Joined (A.level i).point x := by
  rcases ThomRing.level_cases A (fun r n =>
    evaluationSurj (Models.standard ℂ r n) Grass.Charts.span_surjective) x with h|⟨N,a,v,rfl⟩
  · subst x; exact Joined.refl _
  let : T2Space (Frame ℂ i N) := frameHausdorff
  let : T2Space (OnePoint (Utotal i N)) := A.haus i N
  let : T2Space (Utotal i N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (Utotal i N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let E := Models.standard ℂ i N
  have h : IsProperMap (fun v : Std ℂ i => (a,v)) :=
    isProperMap_of_comp_of_t2 (continuous_const.prodMk continuous_id) continuous_snd isProperMap_id
  let j : ℝ → Std ℂ i := fun t _ => (t : ℂ)
  have hj : IsProperMap j :=
    isProperMap_of_comp_of_t2 (continuous_pi fun _ => Complex.continuous_ofReal)
      (Complex.continuous_re.comp (continuous_apply (⟨0,hi⟩ : Fin i))) isProperMap_id
  let p := (properEvaluation E (A.haus i N)).comp h
  have hc := OnePoint.continuous_map (p.comp hj).continuous (by
    rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp (p.comp hj)).2)
  obtain ⟨t,ht⟩ := realPath
  have ht' := ht.map (((A.U i).emb N).continuous.comp hc)
  have h₁ : Joined ((A.U i).inc N ∞) (A.rep a (j t)) := ht'
  rw [A.basedInc] at h₁
  exact h₁.trans ((PathConnectedSpace.joined (j t) v).map
    (((A.U i).emb N).continuous.comp (OnePoint.continuous_coe.comp p.continuous)))

end Points

section Rank
open ThomSpectra OrientedBasisSpec OrthogonalSpec OrientedThomContinuitySpec Cohomology
open OrientedCapLayers.Words (len)
open scoped unitInterval
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  (T : Charts B G W) {E : H} {U : Homology.Theory.{0}}

def rankCW (A : Utower) (i : ℕ) : CW.{0} := by
  letI := (A.U i).cw
  refine ⟨A.level i,A.cg i,?_⟩
  obtain ⟨c,hc⟩ := A.vertex i
  exact ⟨⟨(A.U i).cw,c,hc.symm ▸ Set.mem_singleton _⟩⟩

lemma rankPlus (A : Utower) (i : ℕ) : Plus (ThomHomologySpec.T A i) :=
  @Incidence.plusObj _ _ (A.U i).cw

lemma pointSend (U : Homology.Theory.{0}) (n : ℤ) (X : TopCat.{0}) (b : Plus X)
    (p : Plus pointSpace) {x y : X} (h : Joined x y) :
    send U n p b (ContinuousMap.const _ x) = send U n p b (ContinuousMap.const _ y) := by
  obtain ⟨γ⟩ := h
  apply U.homotopy
  apply Cofiber.hom
  let f : C((obj p).val,C(I,(obj b).val)) :=
    ⟨Sum.elim (fun _ => ⟨fun t => Sum.inl (γ t),continuous_inl.comp γ.continuous⟩)
      (fun _ => ContinuousMap.const _ (obj b).val.point),continuous_const.sumElim continuous_const⟩
  apply Cofiber.rel ⟨fun z => f z.2 z.1,(f.continuous.comp continuous_snd).eval continuous_fst⟩
  · rintro (⟨⟩|⟨⟩)
    · exact congrArg Sum.inl γ.source
    · rfl
  · rintro (⟨⟩|⟨⟩)
    · exact congrArg Sum.inl γ.target
    · rfl
  · exact fun _ => rfl

abbrev rankGroup (G : Grading) (W : MU B) (E : H) (i : ℕ) (n : ℤ) :=
  OrientedBasisSpec.pi G (E ⊗ level W i) n

def reduceMap (i : ℕ) (U : Homology.Theory.{0})
    (e : ∀ n, U.H (OrientedThomContinuitySpec.shift i n) (rankCW W.A i) ≃+
      rankGroup G W E i n) (n : ℤ) :=
  (e n).toAddMonoidHom.comp (U.push (OrientedThomContinuitySpec.shift i n)
    (X := obj (rankPlus W.A i)) (Y := rankCW W.A i) (forget (W.A.level i)))

lemma reduced (i : ℕ) (hi : 0 < i) (U : Homology.Theory.{0})
    (e : ∀ n, U.H (OrientedThomContinuitySpec.shift i n) (rankCW W.A i) ≃+
      rankGroup G W E i n) :
    ReducedComparison W.A i U (rankGroup G W E i) (reduceMap i U e) := by
  refine ⟨hi,fun n => ?_⟩
  let m := OrientedThomContinuitySpec.shift i n
  have ex := reducedExact U (rankCW W.A i) (rankPlus W.A i)
  refine ⟨(e n).surjective.comp (ex Incidence.pointObj m).1,?_⟩
  intro p z
  rw [← pointSend U _ _ _ p (levelJoined W.A hi z)]
  refine Eq.trans ?_ (ex p m).2
  ext x
  simp only [AddMonoidHom.mem_ker,reduceMap,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,AddEquiv.map_eq_zero_iff]
  rfl

end Rank

section Columns
open ThomSpectra OrientedBasisSpec OrthogonalSpec OrientedThomContinuitySpec Cohomology
open IncidenceSpec P202.Cellular
open OrientedCapLayers.Words (susp)
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} {E : H} {U : Homology.Theory.{0}}

abbrev topProjection {J : FinCW.{0}} (Z : Geometry J) {s : ℕ}
    (dim : ∀ x, x ∈ sk J s) : BasedMap (obj Z.whole).val (Z.L s).obj.val :=
  (Z.L s).q.comp (TheoriesSpec.plusMap (A := TopCat.of J.X)
    (X := TopCat.of ↥(sk J s)) ⟨fun x => ⟨x,dim x⟩,continuous_id.subtype_mk _⟩)

structure Coordinates (T : Charts B G W) (E : H) (U : Homology.Theory.{0}) (i : ℕ) where
  P : Free 0 (rankCW W.A i).val
  v : shifted T i P.F ≅ (W.g i).F
  t : ∀ n (K : CW.{0}) (R : Free 0 K.val),
    U.H (OrientedThomContinuitySpec.shift i n) K ≃+
      OrientedBasisSpec.pi G (E ⊗ D.obj (shifted T i R.F)) n
  nat : ∀ n {K J : CW.{0}} (P : Free 0 K.val) (R : Free 0 J.val)
        (f : BasedMap K.val J.val) (v : P.F ⟶ R.F),
      (∀ z, (show Map _ _ from v.hom).level 0 (P.gen z) = R.gen (f z)) →
      ∀ a, t n J R (U.push _ f a) =
        (G.pi n).map (E ◁ D.map ((susp T.N.F i).map v)) (t n K P a)

variable {i k : ℕ}
def Coordinates.rank (c : Coordinates T E U i) (n : ℤ) :
    U.H (OrientedThomContinuitySpec.shift i n) (rankCW W.A i) ≃+ rankGroup G W E i n :=
  (c.t n _ c.P).trans
    (((tensorLeft E ⋙ G.pi n).mapIso (D.mapIso c.v)).addCommGroupIsoToAddEquiv)

abbrev Coordinates.proj (c : Coordinates T E U i) := reduceMap (G := G) (E := E) (W := W) i U c.rank

/-- Transport a finite geometric representative and its top projection
through one set of rank coordinates, in every homological degree. -/
lemma Coordinates.column (c : Coordinates T E U i) (hi : 0 < i)
    {t : Tables W.A} {a : ThomHomologySpec.Mono i k}
    (J : FinCW.{0}) (Z : Geometry J) (dim : ∀ x, x ∈ sk J (deg i k))
    (below : IsEmpty (Cell J.X (deg i k - 1))) (above : IsEmpty (Cell J.X (deg i k + 1)))
    (cyclic : HZ (TopCat.of J.X) (deg i k) ≃ₗ[ℤ] ℤ)
    (f : C(J.X,ThomHomologySpec.T W.A i))
    (hit : Hits t hi a (TopCat.ofHom f))
    (R : Free 0 (obj Z.whole).val) (L : Free 0 (Z.L (deg i k)).obj.val)
    (b : R.F ⟶ c.P.F) (q : R.F ⟶ L.F)
    (hb : ∀ z, (show Map _ _ from b.hom).level 0 (R.gen z) =
      c.P.gen (forget (W.A.level i) (TheoriesSpec.plusMap
        (A := TopCat.of J.X) (X := ThomHomologySpec.T W.A i) f z)))
    (hq : ∀ z, (show Map _ _ from q.hom).level 0 (R.gen z) =
      L.gen (topProjection Z dim z))
    {Y : H} (m : Y ⟶ E ⊗ level W i)
    (y : Y ⟶ E ⊗ D.obj (shifted T i R.F))
    (hy : y ≫ E ◁ D.map ((susp T.N.F i).map b) ≫ E ◁ D.map c.v.hom = m)
    (iso : IsIso (y ≫ E ◁ D.map ((susp T.N.F i).map q)))
    (n : ℤ) {C₀ : Type} [AddCommGroup C₀] (e : C₀ ≃+ OrientedBasisSpec.pi G Y n) :
    GeometricColumn W.A i k U (rankGroup G W E i) c.proj n C₀
      (((G.pi n).map m).hom.comp e.toAddMonoidHom) (t i k hi a) := by
  obtain ⟨g,hg⟩ := hit.primitive cyclic
  let u := c.t n (obj Z.whole) R
  let w := c.t n (Z.L (deg i k)).obj L
  let v := asIso (y ≫ E ◁ D.map ((susp T.N.F i).map q))
  refine ⟨J,Z,dim,below,above,g,f,hg,fun x => u.symm ((G.pi n).map y (e x)),
    (e.trans ((G.pi n).mapIso v).addCommGroupIsoToAddEquiv).trans w.symm,?_,?_⟩
  · intro x
    let F := TheoriesSpec.plusMap (A := TopCat.of J.X) (X := ThomHomologySpec.T W.A i) f
    let z := u.symm ((G.pi n).map y (e x))
    let j := OrientedThomContinuitySpec.shift i n
    change (G.pi n).map (E ◁ D.map c.v.hom) (c.t n _ c.P
      (U.push j (X := obj (rankPlus W.A i)) (Y := rankCW W.A i) (forget (W.A.level i))
        (U.push j (X := obj Z.whole) (Y := obj (rankPlus W.A i)) F z))) =
      (G.pi n).map m (e x)
    rw [← AddMonoidHom.comp_apply,← U.composition,c.nat n R c.P _ b hb]
    have hz : c.t n _ R z = (G.pi n).map y (e x) := u.apply_symm_apply _
    rw [hz,← hy,Functor.map_comp,Functor.map_comp]
    rfl
  · intro j x
    apply w.injective
    change c.t n _ L (U.push _ (X := obj Z.whole) (Y := (Z.L (deg i k)).obj)
      (topProjection Z dim) (u.symm ((G.pi n).map y (e x)))) =
      w (w.symm ((G.pi n).map (y ≫ E ◁ D.map ((susp T.N.F i).map q)) (e x)))
    rw [c.nat n R L _ q hq,w.apply_symm_apply,Functor.map_comp]
    change (G.pi n).map _ (u (u.symm _)) = _
    rw [u.apply_symm_apply]
    rfl

end Columns
section Normalization
open ThomSpectra OrientedBasisSpec OrthogonalSpec OrientedThomContinuitySpec Cohomology
open OrientedCapLayers.Words (len eval vec)
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  (T : Charts B G W) {E : H} {U : Homology.Theory.{0}}

lemma generatorChart {Y : ThomSpectra.U} {n m : ℕ} (g : Generator Y n)
    (X : BasedSpace.{0}) (e : Y.obj.stage n = X) (h : m = n) :
    ∃ (P : Free m X) (u : P.F ≅ g.F), ∀ z,
      HEq (eval u.hom m (P.gen z))
        (point g (cast (congrArg (fun X : BasedSpace.{0} => ↥X) e.symm) z)) := by
  subst m X
  exact ⟨⟨g.F,(g.compare.hom.level n).comp g.gen,g.orthFree⟩,Iso.refl _,fun _ => HEq.rfl⟩

def Standard {i : ℕ} (c : Coordinates T E U i) : Prop :=
  ∀ z : W.A.level i,
    HEq (eval c.v.hom (len i 0)
      (vec B (OrientedCapLayers.Words.mark T) i c.P.F 0 (c.P.gen z)))
      (point (W.g i) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (W.h i).1.symm) z))

lemma standardCoordinates (h : Represented B G E U) (i : ℕ) :
    ∃ c : Coordinates T E U i, Standard T c := by
  obtain ⟨P⟩ := freeAtLevel B (rankCW W.A i) 0
  obtain ⟨R,u,hu⟩ := generatorChart (W.g i) (W.A.level i) (W.h i).1
    (show len i 0 = 2*i by rw [len_eq,zero_add])
  obtain ⟨v,hv⟩ := shiftedFree T (rankCW W.A i) i 0 P R
  choose t ht using shiftedComparison T h i
  refine ⟨⟨P,v ≪≫ u,t,ht⟩,fun z => ?_⟩
  exact (heq_of_eq (congrArg (eval u.hom (len i 0)) (hv z))).trans (hu z)

theorem comparisonExists (h : Represented B G E U) (i : ℕ) (hi : 0 < i) :
    ∃ c : Coordinates T E U i, Standard T c ∧
      ReducedComparison W.A i U (rankGroup G W E i) c.proj := by
  obtain ⟨c,hc⟩ := standardCoordinates T h i
  exact ⟨c,hc,reduced i hi U c.rank⟩

end Normalization

section Initial
open scoped OnePoint
variable {A : Utower} {R : ThomRingSpec.Ring A} {t : Tables A}

lemma initialUnit (R : ThomRingSpec.Ring A) (x : A.level 1) :
    R.act (finCongr (Nat.add_comm 1 0))
      (R.mul 1 0 x (R.η 0 (OnePoint.some 0))) = x := by
  have e : finCongr (Nat.add_comm 1 0) =
      (finAddFlip (m := 1) (n := 0)).trans (finCongr (Nat.zero_add 1)) :=
    Equiv.ext fun _ => by apply Fin.ext; omega
  rw [e,R.comp,R.symm,R.one]

/-- At rank zero the source is the unit. The first structure map on
that point gives the same fiber used to normalize the integral table. -/
lemma initialPad {c : RankOneSpec.Coordinate A R} {e g}
    (h : fiberClass A R c t e g) (d : StructureMaps A) (hd : RankOneSpec.Stage A R d) :
    ∃ q : C(LineSpaces.CP × A.level 0, suspension (suspension (A.level 0))),
      quotientChart e (A.level 0) q ∧
      let j : C(LineSpaces.CP, A.level 1) :=
        ⟨fun p => d 0 (q (p,R.η 0 (OnePoint.some 0))),
          (d 0).hom.continuous.comp (q.continuous.comp (continuous_id.prodMk continuous_const))⟩
      (∀ p, j p = R.η 1 (e p)) ∧ Hits t (by decide : 0 < 1) (oneWord 0) (TopCat.ofHom j) := by
  obtain ⟨q,hq,_,eq⟩ := ThomHomologySuspension.collapse A R d hd e 0
  have hj (p) : d 0 (q (p,R.η 0 (OnePoint.some 0))) = R.η 1 (e p) :=
    (eq p _).trans (initialUnit R _)
  refine ⟨q,hq,hj,?_⟩
  convert Hits.fiber h using 1
  ext p
  exact hj p

end Initial

section Strict
open ThomSpectra OrientedBasisSpec OrthogonalSpec Cohomology OrientedCapLayersSpec
open OrientedCapLayers.Words (Co attach attach_nat projection)
open Functor.LaxMonoidal Functor.Monoidal
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} (S : StageSystem T)

abbrev liftMap {A B : Co} (f : A.obj ⟶ B.obj) : A ⟶ B := ObjectProperty.homMk f

def strictLine (j : ℕ) : (S.U j).F ⊗ T.N.F ⟶ (W.g 1).F :=
  (liftMap (A := (S.U j).F) (B := T.P.F) (S.u j) ▷ T.N.F) ≫ projection T

def strictBlock (W : MU B) (i j : ℕ) : (W.g i).F ⊗ (W.g j).F ⟶ (W.g (i+j)).F :=
  ObjectProperty.homMk (W.mult i j).choose

/-- Keep the cone witness when moving both arrows of a source tree
to cofibrant spectra. -/
inductive Tree : Exp → (i : ℕ) → (A P : Co) → (A ⟶ (W.g i).F) → (A ⟶ P) → Prop
  | unit : Tree 0 0 (𝟙_ Co) (𝟙_ Co) (ObjectProperty.homMk W.unital.choose) (𝟙 _)
  | gen (j : ℕ) (K : CW.{0}) (h : Cells) (b : Cont)
      (M : ConeModel (A := cw h (j+1)) (X := cw h (j+2)) (inc b (j+1)) K)
      (R : Free 0 K.val) (q : (S.U (j+2)).F ⟶ R.F)
      (hq : ∀ z, (show Map _ _ from q.hom).level 0 ((S.U (j+2)).gen z) =
        R.gen (M.fromCone (coneInclusion (inc b (j+1)) z))) :
      Tree (Finsupp.single j 1) 1 ((S.U (j+2)).F ⊗ T.N.F) (R.F ⊗ T.N.F)
        (strictLine S (j+2)) (q ▷ T.N.F)
  | mul {a c : Exp} {k l : ℕ} {A P A' P' : Co}
      {f : A ⟶ (W.g k).F} {g : A' ⟶ (W.g l).F} {p : A ⟶ P} {q : A' ⟶ P'}
      (hf : Tree a k A P f p) (hg : Tree c l A' P' g q) :
      Tree (a+c) (k+l) (A ⊗ A') (P ⊗ P') ((f ⊗ₘ g) ≫ strictBlock W k l) (p ⊗ₘ q)

lemma strictify {a : Exp} {i : ℕ} {A P : H} {f : A ⟶ level W i} {p : A ⟶ P}
    (h : Source S a i A P f p) :
    ∃ (X Y : Co) (b : X ⟶ (W.g i).F) (q : X ⟶ Y)
      (u : A ≅ D.obj X) (v : P ≅ D.obj Y),
      Tree S a i X Y b q ∧ u.hom ≫ D.map b = f ∧ u.hom ≫ D.map q = p ≫ v.hom := by
  induction h with
  | unit v hv =>
    refine ⟨_,_,_,_,εIso D,εIso D,.unit,hv.symm,?_⟩
    rw [D.map_id,Category.comp_id,Category.id_comp]
  | gen j K h b M R q hq =>
    let l : (S.U (j+2)).F ⟶ R.F := ObjectProperty.homMk q
    refine ⟨_,_,_,_,attach T _,attach T _,.gen j K h b M R l hq,?_,(attach_nat T l).symm⟩
    let a : (S.U (j+2)).F ⟶ T.P.F := ObjectProperty.homMk (S.u (j+2))
    change (attach T _).hom ≫ D.map (a ▷ T.N.F ≫ projection T) =
      D.map a ▷ G.S (-2) ≫ reduce T
    rw [D.map_comp,← Category.assoc,← attach_nat,Category.assoc]
    simp only [attach,reduce,Iso.trans_hom,whiskerLeftIso_hom,μIso_hom,Category.assoc]
    rfl
  | @mul a c k l A P A' P' f g p q _ _ ih jh =>
    obtain ⟨X,Y,b,d,u,v,hb,rfl,hp⟩ := ih
    obtain ⟨X',Y',b',d',u',v',hb',rfl,hq⟩ := jh
    refine ⟨_,_,_,_,(u ⊗ᵢ u') ≪≫ μIso D X X',(v ⊗ᵢ v') ≪≫ μIso D Y Y',
      .mul hb hb',?_,?_⟩
    · simp only [Iso.trans_hom,tensorIso_hom,μIso_hom,D.map_comp,Category.assoc,
        ← tensorHom_comp_tensorHom,OrientedThomRealizationSpec.block,μ_natural_assoc]
      rfl
    · simp only [Iso.trans_hom,tensorIso_hom,μIso_hom,Category.assoc,← μ_natural,
        tensorHom_comp_tensorHom_assoc,hp,hq]


/-- The input need only be a map of spectra with the specified top
isomorphism. No factorization of y into a product is used. -/
lemma strictAction {a : Exp} {i : ℕ} {A P : H} {f : A ⟶ level W i} {p : A ⟶ P}
    (h : Source S a i A P f p) {E Y : H} (y : Y ⟶ E ⊗ A) (hy : IsIso (y ≫ E ◁ p)) :
    ∃ (X Z : Co) (b : X ⟶ (W.g i).F) (q : X ⟶ Z) (z : Y ⟶ E ⊗ D.obj X),
      Tree S a i X Z b q ∧ z ≫ E ◁ D.map b = y ≫ E ◁ f ∧ IsIso (z ≫ E ◁ D.map q) := by
  obtain ⟨X,Z,b,q,u,v,tree,hb,hq⟩ := strictify S h
  refine ⟨X,Z,b,q,y ≫ E ◁ u.hom,tree,?_,?_⟩
  · rw [Category.assoc,← MonoidalCategory.whiskerLeft_comp,hb]
  · rw [Category.assoc,← MonoidalCategory.whiskerLeft_comp,hq,
      MonoidalCategory.whiskerLeft_comp,← Category.assoc]
    infer_instance

open OrientedCapLayers.Words (eval pair) in
lemma strictLine_eval (j : ℕ) (x : JointTopology.Bundles.Projective.Lines ℂ j) :
    eval (strictLine S j) 2 (pair B (S.U j).F T.N.F 0 2
      ((S.U j).gen (.inl x)) (OrientedCapLayers.Words.mark T)) =
    line W (ComplexProjectiveSpec.stage j x) := by
  let a : (S.U j).F ⟶ T.P.F := ObjectProperty.homMk (S.u j)
  change eval (projection T) 2 (eval (a ▷ T.N.F) 2
    (pair B (S.U j).F T.N.F 0 2 ((S.U j).gen (.inl x)) (OrientedCapLayers.Words.mark T))) = _
  rw [← tensorHom_id]
  erw [OrientedCapLayers.Words.induced B a (𝟙 T.N.F) (a := 0) (b := 2)]
  have he : eval a 0 ((S.U j).gen (.inl x)) =
      T.P.gen (.inl (ComplexProjectiveSpec.stage j x)) := S.gen j _
  rw [he]
  exact T.project _

def thomPoint (W : MU B) (i : ℕ) (x : W.A.level i) :=
  point (W.g i) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (W.h i).1.symm) x)

open OrientedCapLayers.Words (eval pair) in
lemma strictBlock_eval (W : MU B) (i j : ℕ) (x : W.A.level i) (z : W.A.level j) :
    HEq (eval (strictBlock W i j) (2*i+2*j)
      (pair B (W.g i).F (W.g j).F (2*i) (2*j) (thomPoint W i x) (thomPoint W j z)))
      (thomPoint W (i+j) (W.R.mul i j x z)) := by
  have h := (W.mult i j).choose_spec.1
    (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (W.h i).1.symm) x)
    (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (W.h j).1.symm) z)
  simp only [cast_cast,cast_eq] at h
  exact h

end Strict

section Cells
open P202.Cellular IncidenceSpec P202Specs.CellularChains P202Specs.CellularComparison
open PageProducts.ProductCW (Rect Label)
open P202.Homology.CellularComparison P202.Topology P202.Homology.CellLocalization
open Set
set_option backward.defeqAttrib.useBackward true

/-- Finite source with a unique highest cell separated from the others
by at least two dimensions. This permits the zero-dimensional unit. -/
structure TopCell (X : Type) [TopologicalSpace X] [CWStructure X] (s : ℕ) : Prop where
  fin : Finite (Σ n, Cell X n)
  bound : ∀ n, Cell X n → n = s ∨ n + 2 ≤ s
  single : Nonempty (Cell X s)
  unique : Subsingleton (Cell X s)

namespace TopCell
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] {s t : ℕ}

abbrev space (h : TopCell X s) : FinCW.{0} := { X := X, fin := h.fin }

lemma dim (h : TopCell X s) (x : X) : x ∈ sk h.space s := by
  have hx : x ∈ ⋃ n, ⋃ c, openCell X n c := by rw [CWStructure.cover]; trivial
  obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hx
  have := h.bound n c
  simp only [sk,skeletonLT,mem_iUnion]
  exact ⟨n,by omega,c,hc⟩

lemma above (h : TopCell X s) : IsEmpty (Cell X (s+1)) :=
  ⟨fun c => by have := h.bound _ c; omega⟩

lemma below (h : TopCell X s) (hs : 0 < s) : IsEmpty (Cell X (s-1)) :=
  ⟨fun c => by have := h.bound _ c; omega⟩

lemma cyclic (h : TopCell X s) (hs : 0 < s) :
    Nonempty (HZ (TopCat.of X) s ≃ₗ[ℤ] ℤ) := by
  cases s with
  | zero => omega
  | succ n =>
    have := ThomHomology.includeIso X (n+1) h.above
    have := ThomHomology.projectIso X n (h.below hs)
    have := h.unique
    obtain ⟨c⟩ := h.single
    obtain ⟨e⟩ := P202.Homology.cellularCellGroups X ℤ ℤ (n+1)
    let a := (asIso ((homologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map
      (skeletonToSpace X (n+1+1)))).toLinearEquiv.symm
    exact ⟨a.trans ((asIso (skeletalProjection X ℤ ℤ (n+1))).toLinearEquiv.trans
      (e.trans (Finsupp.uniqueLinearEquiv ℤ ℤ c)))⟩

lemma label_eq (h : TopCell X s) (a b : Label h.space) (ha : a.1 = s) (hb : b.1 = s) :
    a = b := by
  rcases a with ⟨i,c⟩
  rcases b with ⟨j,d⟩
  change i = s at ha
  change j = s at hb
  subst i j
  exact congrArg (Sigma.mk s) (h.unique.elim c d)

lemma product (h : TopCell X s) (k : TopCell Y t) :
    ∃ w : CWStructure (X × Y), letI := w
      ∃ l : TopCell (X × Y) (s+t), ∀ z : X × Y,
        z ∈ sk l.space ((s+t : ℕ) - (1 : ℤ)) ↔
          z.1 ∈ sk h.space ((s : ℤ)-1) ∨ z.2 ∈ sk k.space ((t : ℤ)-1) := by
  obtain ⟨@⟨S,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,hs⟩ :=
    PageProducts.ProductCW.existsCW h.space k.space
  change S = PageProducts.ProductCW.cells h.space k.space at hs
  subst S
  let w : CWStructure (X × Y) := @CWStructure.mk _ _
    (PageProducts.ProductCW.cells h.space k.space) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  letI := w
  have peak (z : Rect h.space k.space (s+t)) : z.val.1.1 = s ∧ z.val.2.1 = t := by
    have := z.property
    have := h.bound _ z.val.1.2
    have := k.bound _ z.val.2.2
    omega
  have l : TopCell (X × Y) (s+t) := by
    refine ⟨PageProducts.ProductCW.finite h.space k.space,?_,?_,?_⟩
    · intro n c
      change Rect h.space k.space n at c
      have := c.property
      have := h.bound _ c.val.1.2
      have := k.bound _ c.val.2.2
      omega
    · exact ⟨(⟨(⟨s,h.single.some⟩,⟨t,k.single.some⟩),rfl⟩ : Rect h.space k.space (s+t))⟩
    · change Subsingleton (Rect h.space k.space (s+t))
      exact ⟨fun a b => Subtype.ext (Prod.ext
        (h.label_eq _ _ (peak a).1 (peak b).1)
        (k.label_eq _ _ (peak a).2 (peak b).2))⟩
  refine ⟨w,l,fun z => ?_⟩
  have iff := PageProducts.ProductCW.stages h.space k.space z (((s+t : ℕ) : ℤ)-1)
  refine iff.trans ?_
  constructor
  · rintro ⟨i,j,hij,hx,hy⟩
    by_cases hi : i < s
    · exact Or.inl (skeletonLT_mono (by omega) hx)
    · exact Or.inr (skeletonLT_mono (by omega) hy)
  · rintro (hx|hy)
    · exact ⟨_,_,by push_cast; omega,hx,k.dim z.2⟩
    · exact ⟨_,_,by push_cast; omega,h.dim z.1,hy⟩


lemma point : ∃ w : CWStructure (PUnit : Type), letI := w
    TopCell (PUnit : Type) 0 := by
  obtain ⟨w,hw,c,hc⟩ := Incidence.pointCells.{0}
  letI := w
  have eq (a : Σ n, Cell (PUnit : Type) n) : a = ⟨0,c⟩ := by
    rcases a with ⟨n,d⟩
    have h : n = 0 := Classical.byContradiction fun hn => (hw n hn).false d
    subst n
    have hd : PUnit.unit ∈ openCell (PUnit : Type) 0 d :=
      ⟨⟨0,by simp⟩,Subsingleton.elim _ _⟩
    exact CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ hd hc
  have : Subsingleton (Σ n, Cell (PUnit : Type) n) :=
    ⟨fun a b => (eq a).trans (eq b).symm⟩
  refine ⟨w,inferInstance,fun n d => Or.inl (congrArg Sigma.fst (eq ⟨n,d⟩)),⟨c⟩,?_⟩
  exact ⟨fun a b => (Sigma.mk.inj ((eq ⟨0,a⟩).trans (eq ⟨0,b⟩).symm)).2 |> eq_of_heq⟩

open Grass Projective ComplexProjectiveSpec in
lemma projective (j : ℕ) :
    ∃ w : CWStructure (Lines ℂ (j+1)), letI := w
      ∃ h : TopCell (Lines ℂ (j+1)) (2*(j+1)),
        sk h.space (((2*(j+1) : ℕ) : ℤ)-1) = range (ComplexProjective.inc (Nat.le_succ j)) := by
  obtain ⟨M,_⟩ := LineSpaces.complexCells
  letI := M.cw
  obtain ⟨A,_,ha,emb,w,e,he⟩ := M.stages (j+2)
  letI := w
  let V := Lines ℂ (j+1)
  let l (n : ℕ) (c : Cell V n) := M.label ⟨n,(e n c).val⟩
  have num (n) (c : Cell V n) : 2*(l n c 0) = n := by
    simpa [Schubert.dim,l] using M.dimension n (e n c).val
  have bd (n) (c : Cell V n) : l n c 0 < j+2 := (ha _ _).mp (e n c).property 0
  have un (n) : Subsingleton (Cell V n) := by
    constructor
    intro a b
    have h : l n a = l n b := by
      ext i
      rw [Subsingleton.elim i 0]
      have := num n a
      have := num n b
      omega
    exact (e n).injective (Subtype.ext (eq_of_heq (Sigma.mk.inj (M.label.injective h)).2))
  have bound (n) (c : Cell V n) : n = 2*(j+1) ∨ n+2 ≤ 2*(j+1) := by
    have := num n c
    have := bd n c
    omega
  let idx : Grass.Charts.Index 1 :=
    ⟨⟨fun _ => j+1,fun _ _ _ => Subsingleton.elim _ _⟩,by
      intro a b; rw [Subsingleton.elim a b]; simp⟩
  obtain ⟨⟨m,c⟩,hc⟩ := M.label.surjective idx
  have hm : m = 2*(j+1) := by
    have d := M.dimension m c
    rw [hc] at d
    simpa [Schubert.dim,idx] using d.symm
  subst m
  have mem : c ∈ A.cells _ := (ha _ c).mpr (by rw [hc]; exact fun _ => Nat.lt_succ_self _)
  have h : TopCell V (2*(j+1)) := by
    refine ⟨?_,bound,⟨(e _).symm ⟨c,mem⟩⟩,un _⟩
    let f : (Σ n, Cell V n) → Fin (2*(j+1)+1) :=
      fun a => ⟨a.1,by have := bound a.1 a.2; omega⟩
    apply Finite.of_injective f
    rintro ⟨n,a⟩ ⟨m,b⟩ heq
    have : n = m := congrArg Fin.val heq
    subst m
    exact congrArg (Sigma.mk n) ((un n).elim a b)
  refine ⟨w,h,?_⟩
  obtain ⟨D,hD,hd,_⟩ := M.stages (j+1)
  have lift (x : V) : stage (j+1) x ∈ D.carrier ↔
      x ∈ range (ComplexProjective.inc (Nat.le_succ j)) := by
    rw [hD]
    exact ⟨fun ⟨y,hy⟩ => ⟨y,emb.injective hy⟩,by rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩⟩
  have low (n) (d : Cell RankOneSpec.P n) : d ∈ D.cells n ↔ n < 2*(j+1) := by
    rw [hd]
    have := M.dimension n d
    simp [Schubert.dim] at this
    simp only [Schubert.bounded,Fin.forall_fin_one]
    omega
  ext x
  rw [← lift]
  simp only [sk,skeletonLT,Subcomplex.carrier,mem_iUnion,Subtype.exists]
  constructor
  · rintro ⟨n,hn,d,z,hz⟩
    refine ⟨n,(e n d).val,(low n _).mpr (by omega),z,?_⟩
    exact (he n d (interiorInclusion n z)).symm.trans (congrArg (stage (j+1)) hz)
  · rintro ⟨n,d,hD,z,hz⟩
    have hn := (low n d).mp hD
    have ha' : d ∈ A.cells n := (ha n d).mpr fun u =>
      lt_trans ((hd n d).mp hD u) (Nat.lt_succ_self _)
    obtain ⟨b,hb⟩ := (e n).surjective ⟨d,ha'⟩
    refine ⟨n,by omega,b,z,emb.injective ?_⟩
    have eq := he n b (interiorInclusion n z)
    rw [hb] at eq
    exact eq.trans hz

end TopCell
end Cells

section Quotients
open P202.Cellular IncidenceSpec Cohomology SpaceBridge Topology
open private identifyCollapse smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
open private collapseRel_eq_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
namespace TopCell
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] {s t : ℕ}

lemma compact (h : TopCell X s) : CompactSpace X := by
  have := h.fin
  obtain ⟨m,hm⟩ := Incidence.bounded h.space
  exact ⟨hm ▸ P202.Topology.PartialSkeletonAttachment.skeleton_compact (X := X) m⟩

abbrev layer (h : TopCell X s) (Z : Geometry h.space) := (Z.L s).obj
abbrev collapse (h : TopCell X s) (Z : Geometry h.space) :=
  topProjection Z (s := s) h.dim

lemma collapse_quot (h : TopCell X s) (Z : Geometry h.space) :
    IsQuotientMap (h.collapse Z) := by
  let e : X ≃ₜ ↥(sk h.space s) :=
    ⟨⟨fun x => ⟨x,h.dim x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩,
      continuous_id.subtype_mk _,continuous_subtype_val⟩
  have eq : (h.collapse Z).hom.toFun = (Z.L s).q ∘
      (e.sumCongr (Homeomorph.refl (PUnit : Type))) := by
    funext z; cases z <;> rfl
  change IsQuotientMap (h.collapse Z).hom.toFun
  rw [eq]
  exact (Z.L s).quot.comp (Homeomorph.isQuotientMap _)

lemma collapse_base (h : TopCell X s) (Z : Geometry h.space) (x : X) :
    h.collapse Z (.inl x) = (h.layer Z).val.point ↔ x ∈ sk h.space ((s : ℤ)-1) :=
  (Z.L s).base ⟨x,h.dim x⟩

lemma collapse_sep (h : TopCell X s) (Z : Geometry h.space) (x y : X)
    (e : h.collapse Z (.inl x) = h.collapse Z (.inl y)) :
    x = y ∨ x ∈ sk h.space ((s : ℤ)-1) :=
  ((Z.L s).sep ⟨x,h.dim x⟩ ⟨y,h.dim y⟩ e).imp_left (congrArg Subtype.val)

lemma collapse_cases (h : TopCell X s) (Z : Geometry h.space) (x : (h.layer Z).val) :
    x = (h.layer Z).val.point ∨ ∃ y : X, h.collapse Z (.inl y) = x := by
  obtain ⟨(y|⟨⟩),rfl⟩ := (h.collapse_quot Z).surjective x
  · exact .inr ⟨y,rfl⟩
  · exact .inl (h.collapse Z).point_eq

lemma layer_compact (h : TopCell X s) (Z : Geometry h.space) :
    CompactSpace (h.layer Z).val := by
  have := h.compact
  have : CompactSpace (Spaces.plus (TopCat.of X)) :=
    (inferInstance : CompactSpace (X ⊕ (PUnit : Type)))
  exact (h.collapse_quot Z).surjective.compactSpace (h.collapse Z).hom.continuous

lemma layer_haus (h : TopCell X s) (Z : Geometry h.space) : T2Space (h.layer Z).val :=
  letI := (h.layer Z).property.2.some.val
  CWStructure.hausdorff
end TopCell

/-- The quotient in the given CW geometry is canonical even when its
target is presented differently. Agreement on all actual points is retained. -/
structure CollapseMap {X : Type} [TopologicalSpace X] (s : X → Prop) (K : BasedSpace.{0})
    (f : C(X,K)) : Prop where
  base : ∀ x, f x = K.point ↔ s x
  sep : ∀ x y, f x = f y → ¬ s x → x = y
  onto : ∀ z : K, z ≠ K.point → ∃ x, f x = z

namespace CollapseMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : X → Prop} {t : Y → Prop}
    {K L Z : BasedSpace.{0}} {f : C(X,K)} {g : C(Y,L)}

lemma identify [CompactSpace X] [T2Space K] [T2Space Z]
    (a : CollapseMap s K f) {u : C(X,Z)} (b : CollapseMap s Z u) :
    ∃ e : K ≃ₜ Z, e K.point = Z.point ∧ ∀ x, e (f x) = u x := by
  obtain ⟨i,hp,hi⟩ := identifyCollapse s K f a.base a.sep a.onto
  obtain ⟨j,hq,hj⟩ := identifyCollapse s Z u b.base b.sep b.onto
  exact ⟨i.symm.trans j,(congrArg j (i.symm_apply_eq.mpr hp.symm)).trans hq,
    fun x => (congrArg j (i.symm_apply_eq.mpr (hi x).symm)).trans (hj x)⟩

lemma product [CompactSpace K] [T2Space K] [CompactSpace L] [T2Space L]
    (a : CollapseMap s K f) (b : CollapseMap t L g) :
    ∃ u : C(X × Y,smash K L), CollapseMap (fun p => s p.1 ∨ t p.2) (smash K L) u ∧
      ∀ x y, u (x,y) = smashPoint K L (f x) (g y) := by
  let v : X × Y → K × L := fun p => (f p.1,g p.2)
  let u : C(X × Y,smash K L) := ⟨fun p => smashPoint K L (v p).1 (v p).2,
    (smashFacts K L).1.comp (f.continuous.prodMap g.continuous)⟩
  let w := fun p : K × L => p.1 = K.point ∨ p.2 = L.point
  have eq (p) : w (v p) ↔ s p.1 ∨ t p.2 := or_congr (a.base _) (b.base _)
  refine ⟨u,⟨?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro p
    rw [← eq]
    exact ⟨fun e => ((collapseRel_eq_iff (S := w) (v p) (K.point,L.point)).mp e).elim
      (fun e => Or.inl (congrArg Prod.fst e)) And.left,fun e => smashBase e⟩
  · intro p q e hp
    have E := ((collapseRel_eq_iff (S := w) (v p) (v q)).mp e).resolve_right
      (fun h => hp ((eq p).mp h.1))
    exact Prod.ext (a.sep _ _ (congrArg Prod.fst E) (fun h => hp (.inl h)))
      (b.sep _ _ (congrArg Prod.snd E) (fun h => hp (.inr h)))
  · intro z hz
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ K L).surjective z
    obtain ⟨x',rfl⟩ := a.onto x (fun e => hz (smashBase (.inl e)))
    obtain ⟨y',rfl⟩ := b.onto y (fun e => hz (smashBase (.inr e)))
    exact ⟨(x',y'),rfl⟩

end CollapseMap

namespace TopCell
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] {s t : ℕ}

def face (h : TopCell X s) (Z : Geometry h.space) : C(X,(h.layer Z).val) :=
  ⟨fun x => h.collapse Z (.inl x),(h.collapse Z).hom.continuous.comp continuous_inl⟩

lemma face_spec (h : TopCell X s) (Z : Geometry h.space) :
    CollapseMap (fun x => x ∈ sk h.space ((s : ℤ)-1)) (h.layer Z).val (h.face Z) :=
  ⟨h.collapse_base Z,fun x y e ne => (h.collapse_sep Z x y e).resolve_right ne,
    fun z ne => (h.collapse_cases Z z).resolve_left ne⟩

abbrev plus (X : Type) [TopologicalSpace X] := Spaces.plus (TopCat.of X)
def put (X : Type) [TopologicalSpace X] : C(X,plus X) := ⟨Sum.inl,continuous_inl⟩

lemma put_spec (X : Type) [TopologicalSpace X] :
    CollapseMap (fun _ => False) (plus X) (put X) := by
  refine ⟨fun x => ⟨fun e => (by cases e),False.elim⟩,fun _ _ e _ => Sum.inl.inj e,?_⟩
  rintro (x|⟨⟩) ne
  · exact ⟨x,rfl⟩
  · exact (ne rfl).elim

lemma wholeProduct (h : TopCell X s) (k : TopCell Y t) :
    ∃ e : smash (plus X) (plus Y) ≃ₜ plus (X × Y),
      e (smash (plus X) (plus Y)).point = (plus (X × Y)).point ∧
      ∀ x y, e (smashPoint (plus X) (plus Y) (.inl x) (.inl y)) = Sum.inl (x,y) := by
  have := h.compact
  have := k.compact
  have : CompactSpace (plus X) := (inferInstance : CompactSpace (X ⊕ (PUnit : Type)))
  have : CompactSpace (plus Y) := (inferInstance : CompactSpace (Y ⊕ (PUnit : Type)))
  have : T2Space (plus X) := (inferInstance : T2Space (X ⊕ (PUnit : Type)))
  have : T2Space (plus Y) := (inferInstance : T2Space (Y ⊕ (PUnit : Type)))
  have : T2Space (plus (X × Y)) := (inferInstance : T2Space ((X × Y) ⊕ (PUnit : Type)))
  have := (smashFacts (plus X) (plus Y)).2
  obtain ⟨u,hu,eq⟩ := (put_spec X).product (put_spec Y)
  have a : CollapseMap (fun _ => False) _ u := by simpa only [or_self] using hu
  obtain ⟨e,he,hp⟩ := a.identify (put_spec (X × Y))
  exact ⟨e,he,fun x y => (congrArg e (eq x y).symm).trans (hp (x,y))⟩

lemma layerProduct (h : TopCell X s) (k : TopCell Y t)
    (G : Geometry h.space) (H : Geometry k.space)
    [CWStructure (X × Y)] (l : TopCell (X × Y) (s+t))
    (hl : ∀ z : X × Y, z ∈ sk l.space (((s+t : ℕ) : ℤ)-1) ↔
      z.1 ∈ sk h.space ((s : ℤ)-1) ∨ z.2 ∈ sk k.space ((t : ℤ)-1))
    (J : Geometry l.space) :
    let A := (h.layer G).val
    let B := (k.layer H).val
    ∃ e : smash A B ≃ₜ (l.layer J).val, e (smash A B).point = (l.layer J).val.point ∧
      ∀ x y, e (smashPoint A B (h.face G x) (k.face H y)) = l.face J (x,y) := by
  have := h.layer_compact G
  have := k.layer_compact H
  have := h.layer_haus G
  have := k.layer_haus H
  have := l.layer_haus J
  have := l.compact
  have := (smashFacts (h.layer G).val (k.layer H).val).2
  obtain ⟨u,hu,eq⟩ := (h.face_spec G).product (k.face_spec H)
  have e : (fun z => z ∈ sk l.space (((s+t : ℕ) : ℤ)-1)) =
      fun z => z.1 ∈ sk h.space ((s : ℤ)-1) ∨ z.2 ∈ sk k.space ((t : ℤ)-1) :=
    funext fun z => propext (hl z)
  rw [← e] at hu
  obtain ⟨v,hv,hp⟩ := hu.identify (l.face_spec J)
  exact ⟨v,hv,fun x y => (congrArg v (eq x y).symm).trans (hp (x,y))⟩

end TopCell
end Quotients
section Cone
open P202.Cellular IncidenceSpec Cohomology OrientedCapLayersSpec
open OrientedCapLayers.QuotientCell (coneHEP)
open JointTopology.Bundles.Projective (Lines)
set_option backward.defeqAttrib.useBackward true

open ThomSpectra
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided]
variable (dummy : Presentation)
include dummy in
lemma projectiveCone (j : ℕ) [CWStructure (Lines ℂ (j+1))]
    (a : TopCell (Lines ℂ (j+1)) (2*(j+1)))
    (ha : sk a.space (((2*(j+1) : ℕ) : ℤ)-1) = Set.range (ComplexProjective.inc (Nat.le_succ j)))
    (Z : Geometry a.space) (h : Cells) (b : Cont) :
    ∃ D : ConeModel (A := cw h j) (X := cw h (j+1)) (inc b j) (a.layer Z),
      D.fromCone.comp (coneInclusion (inc b j)) = a.collapse Z := by
  have mem (x : Lines ℂ (j+1)) :
      a.collapse Z (.inl x) = (a.layer Z).val.point ↔ Sum.inl x ∈ Set.range (inc b j) := by
    rw [a.collapse_base,ha]
    constructor
    · rintro ⟨y,rfl⟩; exact ⟨.inl y,rfl⟩
    · rintro ⟨(y|⟨⟩),e⟩
      · exact ⟨y,Sum.inl.inj e⟩
      · cases e
  have base : Sum.inr PUnit.unit ∈ Set.range (inc b j) := ⟨.inr .unit,rfl⟩
  have ker (x y) (e : a.collapse Z x = a.collapse Z y) :
      x = y ∨ x ∈ Set.range (inc b j) ∧ y ∈ Set.range (inc b j) := by
    rcases x with x|⟨⟩ <;> rcases y with y|⟨⟩
    · rcases a.collapse_sep Z x y e with rfl|hx
      · exact Or.inl rfl
      have he := (a.collapse_base Z x).mpr hx
      exact Or.inr ⟨(mem x).mp he,(mem y).mp (e.symm.trans he)⟩
    · exact Or.inr ⟨(mem x).mp (e.trans (a.collapse Z).point_eq),base⟩
    · exact Or.inr ⟨base,(mem y).mp (e.symm.trans (a.collapse Z).point_eq)⟩
    · exact Or.inl rfl
  have zero (x) : a.collapse Z (inc b j x) = (a.layer Z).val.point := by
    rcases x with x|⟨⟩
    · exact (mem (ComplexProjective.inc (Nat.le_succ j) x)).mpr ⟨.inl x,rfl⟩
    · exact (a.collapse Z).point_eq
  obtain ⟨F,h0,ht⟩ := coneHEP j
  obtain ⟨D,hd,_⟩ := Incidence.quotientCone (A := cw h j) (X := cw h (j+1)) (Y := a.layer Z)
    (inc b j) (a.collapse Z) (a.collapse_quot Z) ker zero F h0 ht
  exact ⟨D,BasedMap.ext hd⟩


open ThomSpectra OrientedBasisSpec OrthogonalSpec ExactSpec
open OrientedCapLayers (freeComparison freeComparison_nat)
open Exactness (fmap fmapId fmapComp fmapHt)
variable (B : Presentation)
  {A X K J : CW.{0}} {f : BasedMap A.val X.val}

abbrev coneObject {A X : CW.{0}} (f : BasedMap A.val X.val) : Spaces.Objects.{0} :=
  ⟨mappingCone f,Cofiber.convenient f A.property.1 X.property.1⟩

def coneIso (M : ConeModel (A := A) (X := X) f K) :
    L.obj (Sequential.suspensionSpectrumOf (coneObject (A := A) (X := X) f)) ≅
      OrientedCapLayers.susp K where
  hom := fmap (X := coneObject (A := A) (X := X) f) (Y := space K) M.fromCone
  inv := fmap (X := space K) (Y := coneObject (A := A) (X := X) f) M.toCone
  hom_inv_id := (fmapComp (A := coneObject (A := A) (X := X) f) (X := space K)
    (Y := coneObject (A := A) (X := X) f) _ _).symm.trans
    ((fmapHt (X := coneObject (A := A) (X := X) f) (Y := coneObject (A := A) (X := X) f)
      M.right).trans (fmapId _))
  inv_hom_id := (fmapComp (A := space K) (X := coneObject (A := A) (X := X) f)
    (Y := space K) _ _).symm.trans
    ((fmapHt (X := space K) (Y := space K) M.left).trans (fmapId _))

def fromCone (M : ConeModel (A := A) (X := X) f K) (R : Free 0 K.val) :=
  B.res.inverse.mapIso (coneIso M) ≪≫ freeComparison B K R

lemma coneNaturality (M : ConeModel (A := A) (X := X) f K)
    (P : Free 0 X.val) (R : Free 0 K.val) (q : P.F ⟶ R.F)
    (hq : ∀ x, (show Map _ _ from q.hom).level 0 (P.gen x) =
      R.gen (M.fromCone (coneInclusion f x))) :
    B.res.inverse.map (fmap (X := space X) (Y := coneObject (A := A) (X := X) f)
      (coneInclusion f)) ≫ (fromCone B M R).hom =
    (freeComparison B X P).hom ≫ D.map q := by
  change _ ≫ B.res.inverse.map (fmap (X := coneObject (A := A) (X := X) f)
    (Y := space K) M.fromCone) ≫ (freeComparison B K R).hom = _
  rw [← Category.assoc,← B.res.inverse.map_comp,← fmapComp]
  exact freeComparison_nat B (K := X) (J := K) P R (M.fromCone.comp (coneInclusion f)) q.hom hq

open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
include B
/-- Cone choices at a projective leaf change the target by an isomorphism
that commutes with the projection, including after tensoring by N. -/
lemma coneChange (M : ConeModel (A := A) (X := X) f K) (M' : ConeModel (A := A) (X := X) f J)
    (P : Free 0 X.val) (R : Free 0 K.val) (R' : Free 0 J.val)
    (q : P.F ⟶ R.F) (q' : P.F ⟶ R'.F)
    (hq : ∀ x, (show Map _ _ from q.hom).level 0 (P.gen x) =
      R.gen (M.fromCone (coneInclusion f x)))
    (hq' : ∀ x, (show Map _ _ from q'.hom).level 0 (P.gen x) =
      R'.gen (M'.fromCone (coneInclusion f x))) (N : CofibrantObject C) :
    ∃ v : D.obj (R.F ⊗ N) ≅ D.obj (R'.F ⊗ N),
      D.map (q ▷ N) ≫ v.hom = D.map (q' ▷ N) := by
  let u := (fromCone B M R).symm ≪≫ fromCone B M' R'
  have eq : D.map q ≫ u.hom = D.map q' := by
    apply (cancel_epi (freeComparison B X P).hom).mp
    rw [← Category.assoc,← coneNaturality B M P R q hq,← coneNaturality B M' P R' q' hq',
      Category.assoc]
    simp [u]
  refine ⟨(μIso D R.F N).symm ≪≫ (u ▷ᵢ D.obj N) ≪≫ μIso D R'.F N,?_⟩
  simp only [Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,μIso_hom,μIso_inv]
  rw [← Category.assoc,← δ_natural_left,Category.assoc,← comp_whiskerRight_assoc,eq,
    μ_natural_left,δ_μ_assoc]

end Cone

section Table
open scoped OnePoint
variable {A : Utower} {R : ThomRingSpec.Ring A} {t : Tables A}
  {i j k l : ℕ} {X Y : TopCat.{0}}

lemma rightUnit (R : ThomRingSpec.Ring A) (i : ℕ) (x : A.level i) :
    R.mul i 0 x (R.η 0 (OnePoint.some 0)) = x := by
  have e : (finAddFlip (m := i) (n := 0)).trans (finCongr (Nat.zero_add i)) =
      Equiv.refl (Fin i) := by
    apply Equiv.ext
    rintro ⟨k,h⟩
    apply Fin.ext
    change (finAddFlip (m := i) (n := 0) ⟨k,h⟩).val = k
    rw [finAddFlip_apply_mk_left (m := i) (n := 0) (show k < i from h)]
    exact Nat.zero_add k
  have h := R.comp (finAddFlip (m := i) (n := 0)) (finCongr (Nat.zero_add i))
    (R.mul i 0 x (R.η 0 (OnePoint.some 0)))
  erw [e,R.id i,R.symm i 0,R.one] at h
  exact h

inductive Carries (R : ThomRingSpec.Ring A) (t : Tables A) {X : TopCat.{0}} :
    (i k : ℕ) → Exp → (X ⟶ T A i) → Prop
  | unit (f : X ⟶ T A 0) (x : X) (hf : ∀ y, f y = R.η 0 (OnePoint.some 0)) :
      Carries R t 0 0 0 f
  | pos {i k : ℕ} {f : X ⟶ T A i} {a : ThomHomologySpec.Mono i k}
      {hi : 0 < i} (hit : Hits t hi a f) : Carries R t i k a.val f

lemma Carries.lift {a : Exp} {f : X ⟶ T A i} (h : Carries R t i k a f)
    {g : Y ⟶ T A j} (hij : j = i) (u : X ⟶ Y)
    (hu : ∀ x, R.act (finCongr hij) (g (u x)) = f x)
    (hz : j = 0 → Function.Surjective u) : Carries R t j k a g := by
  subst j
  simp only [finCongr_refl,R.id] at hu
  cases h with
  | unit f x hf =>
    refine .unit _ (u x) ?_
    intro y
    obtain ⟨z,rfl⟩ := hz rfl y
    exact (hu z).trans (hf z)
  | @pos i k f a hi hit =>
    obtain ⟨x,hx⟩ := hit
    have eq : u ≫ g = f := by ext z; exact hu z
    refine .pos (a := a) (hi := hi) ⟨pushZ u x,?_⟩
    unfold pushZ
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,eq]
    exact hx

lemma Carries.mul [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (hb : blocks A R t) {a b : Exp} {f : X ⟶ T A i} {g : Y ⟶ T A j}
    (hf : Carries R t i k a f) (hg : Carries R t j l b g) :
    Carries R t (i+j) (k+l) (a+b) (blockMap R f g) := by
  cases hf with
  | unit f x hf =>
    cases hg with
    | unit g y hg =>
      rw [add_zero (0 : Exp)]
      refine .unit _ (x,y) ?_
      intro z
      change R.mul 0 0 (f z.1) (g z.2) = _
      rw [hg,rightUnit,hf]
    | @pos j l g b hj h =>
      rw [zero_add (b.val),Nat.zero_add l]
      refine (Carries.pos (R := R) h).lift (Nat.zero_add j)
        (TopCat.ofHom (⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩ : C(Y,X × Y))) ?_
        (by omega)
      intro y
      change R.act _ (R.mul 0 j (f x) (g y)) = g y
      rw [hf,R.one]
  | @pos i k f a hi h =>
    cases hg with
    | unit g y hg =>
      rw [add_zero a.val]
      refine (Carries.pos (R := R) h).lift (Nat.add_zero i)
        (TopCat.ofHom (⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩ : C(X,X × Y))) ?_
        (by omega)
      intro x
      change R.act (Equiv.refl (Fin i)) (R.mul i 0 (f x) (g y)) = f x
      rw [R.id,hg,rightUnit]
    | @pos j l g b hj h' =>
      let d : ThomHomologySpec.Mono (i+j) (k+l) := ⟨a.val+b.val,by
        rw [add_weight,add_length,a.property.1,b.property.1]
        exact ⟨rfl,Nat.add_le_add a.property.2 b.property.2⟩⟩
      exact .pos (h.mul hb h' d rfl)

end Table

section Realize
open ThomSpectra OrientedBasisSpec OrthogonalSpec Cohomology OrientedCapLayersSpec
open P202.Cellular IncidenceSpec
open OrientedCapLayers.Words (Co eval pair lev tensor_iso)
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} {S : StageSystem T}

def Diagram (W : MU B) (t : Tables W.A) (a : Exp) (i k : ℕ) {A Z : Co}
    (f : A ⟶ (W.g i).F) (p : A ⟶ Z) : Prop :=
  ∃ (X : TopCat.{0}) (_ : CWStructure X) (s n : ℕ) (_ : s = deg i k) (_ : n = 2*i)
    (h : TopCell X s) (J : Geometry h.space) (g : X ⟶ ThomHomologySpec.T W.A i)
    (P : Free n (TopCell.plus X)) (R : Free n (h.layer J).val)
    (u : P.F ≅ A) (v : D.obj Z ≅ D.obj R.F) (b : P.F ⟶ R.F),
    Carries W.R t i k a g ∧
    (∀ x : X, HEq (eval (u.hom ≫ f) n (P.gen (.inl x))) (thomPoint W i (g x))) ∧
    (∀ x : X, eval b n (P.gen (.inl x)) = R.gen (h.face J x)) ∧
    D.map (u.hom ≫ p) ≫ v.hom = D.map b

lemma eval_inv {A Z : Co} (u : A ≅ Z) {n : ℕ} {x : lev A n} {y : lev Z n}
    (h : eval u.hom n x = y) : eval u.inv n y = x := by
  subst y
  rw [← OrientedCapLayers.Words.comp,u.hom_inv_id]
  rfl

lemma block_pair {i j n m : ℕ} (hn : n = 2*i) (hm : m = 2*j)
    (x : lev (W.g i).F n) (y : lev (W.g j).F m)
    (z : W.A.level i) (w : W.A.level j)
    (hx : HEq x (thomPoint W i z)) (hy : HEq y (thomPoint W j w)) :
    HEq (eval (strictBlock W i j) (n+m)
      (pair B (W.g i).F (W.g j).F n m x y))
      (thomPoint W (i+j) (W.R.mul i j z w)) := by
  subst n m
  rw [eq_of_heq hx,eq_of_heq hy]
  exact strictBlock_eval W i j z w

lemma diagram_tensor {A A' Z Z' R R' : Co}
    {p : A ⟶ Z} {q : A' ⟶ Z'} {b : A ⟶ R} {c : A' ⟶ R'}
    (v : D.obj Z ≅ D.obj R) (w : D.obj Z' ≅ D.obj R')
    (hp : D.map p ≫ v.hom = D.map b) (hq : D.map q ≫ w.hom = D.map c) :
    ∃ e : D.obj (Z ⊗ Z') ≅ D.obj (R ⊗ R'), D.map (p ⊗ₘ q) ≫ e.hom = D.map (b ⊗ₘ c) := by
  refine ⟨(μIso D Z Z').symm ≪≫ (v ⊗ᵢ w) ≪≫ μIso D R R',?_⟩
  simp only [Iso.trans_hom,Iso.symm_hom,tensorIso_hom,μIso_hom,μIso_inv]
  rw [← Category.assoc,← δ_natural,Category.assoc,tensorHom_comp_tensorHom_assoc,
    hp,hq,μ_natural,δ_μ_assoc]

lemma Diagram.mul {t : Tables W.A} (hb : blocks W.A W.R t)
    {i j k l : ℕ} {a d : Exp} {A Z A' Z' : Co}
    {f : A ⟶ (W.g i).F} {p : A ⟶ Z} {f' : A' ⟶ (W.g j).F} {p' : A' ⟶ Z'}
    (hf : Diagram W t a i k f p) (hf' : Diagram W t d j l f' p') :
    Diagram W t (a+d) (i+j) (k+l) ((f ⊗ₘ f') ≫ strictBlock W i j) (p ⊗ₘ p') := by
  obtain ⟨X,c,s,n,hs,hn,h,J,g,P,R,u,v,b,hg,hf,hb₁,hp⟩ := hf
  obtain ⟨Y,c',s',m,hs',hm,h',J',g',P',R',u',v',b',hg',hf',hb₂,hp'⟩ := hf'
  have := h.compact
  have := h'.compact
  obtain ⟨w,l₀,hl⟩ := h.product h'
  letI := w
  let L := Incidence.geometry l₀.space
  obtain ⟨P₀⟩ := freeAtLevel B ⟨_,L.whole⟩ (n+m)
  obtain ⟨R₀⟩ := freeAtLevel B (l₀.layer L) (n+m)
  obtain ⟨e,he,ep⟩ := h.wholeProduct h'
  obtain ⟨a₀,ha₀⟩ := tensor_iso B J.whole.1 J'.whole.1 P P' P₀ e he
  obtain ⟨r,hr,rp⟩ := h.layerProduct h' J J' l₀ hl L
  obtain ⟨z,hz⟩ := tensor_iso B (h.layer J).property.1 (h'.layer J').property.1 R R' R₀ r hr
  obtain ⟨v₀,hv₀⟩ := diagram_tensor v v' hp hp'
  have hi (x : X) (y : Y) :
      eval a₀.inv (n+m) (P₀.gen (.inl (x,y))) =
        pair B P.F P'.F n m (P.gen (.inl x)) (P'.gen (.inl y)) := by
    apply eval_inv
    rw [ha₀,ep]
  refine ⟨productSpace X Y,w,s+s',n+m,by unfold deg at *; omega,by omega,
    l₀,L,blockMap W.R g g',P₀,R₀,a₀.symm ≪≫ (u ⊗ᵢ u'),v₀ ≪≫ D.mapIso z,
    a₀.inv ≫ (b ⊗ₘ b') ≫ z.hom,hg.mul hb hg',?_,?_,?_⟩
  · rintro ⟨x,y⟩
    simp only [Iso.trans_hom,Iso.symm_hom,tensorIso_hom,Category.assoc,
      tensorHom_comp_tensorHom_assoc]
    erw [OrientedCapLayers.Words.comp,hi,OrientedCapLayers.Words.comp,
      OrientedCapLayers.Words.induced B]
    exact block_pair hn hm _ _ _ _ (hf x) (hf' y)
  · rintro ⟨x,y⟩
    erw [OrientedCapLayers.Words.comp,hi,OrientedCapLayers.Words.comp,
      OrientedCapLayers.Words.induced B,hb₁,hb₂,hz,rp]
    rfl
  · simp only [Iso.trans_hom,Iso.symm_hom,tensorIso_hom,Functor.mapIso_hom,
      Category.assoc,tensorHom_comp_tensorHom]
    rw [D.map_comp,D.map_comp,Category.assoc,← Category.assoc (D.map (_ ⊗ₘ _)),hv₀,
      D.map_comp]

def moveFree {n : ℕ} {X Y : BasedSpace.{0}} (P : Free n X)
    (e : X ≃ₜ Y) (he : e X.point = Y.point) : Free n Y where
  F := P.F
  gen := P.gen.comp ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr he.symm⟩
  universal Z f := by
    obtain ⟨v,hv,hu⟩ := P.universal Z (f.comp ⟨⟨e,e.continuous⟩,he⟩)
    refine ⟨v,fun y => ?_,fun w hw => hu w (fun x => ?_)⟩
    · exact (hv (e.symm y)).trans (congrArg f (e.apply_symm_apply y))
    · have h := hw (e x)
      change (show Map _ _ from w).level n (P.gen (e.symm (e x))) = f (e x) at h
      rw [e.symm_apply_apply] at h
      exact h

lemma Diagram.unit (W : MU B) (t : Tables W.A) :
    Diagram W t 0 0 0 (A := 𝟙_ Co) (ObjectProperty.homMk W.unital.choose) (𝟙 _) := by
  obtain ⟨w,h⟩ := TopCell.point
  letI := w
  let J := Incidence.geometry h.space
  have := h.layer_haus J
  have : T2Space (TopCell.plus (PUnit : Type)) :=
    (inferInstance : T2Space ((PUnit : Type) ⊕ (PUnit : Type)))
  have ha : CollapseMap (fun _ => False) _ (h.face J) := by
    simpa [sk,skeletonLT] using h.face_spec J
  obtain ⟨e,he,hp⟩ := (TopCell.put_spec _).identify ha
  let P := OrientedThomContinuity.unitFree B J.whole
  let g : TopCat.of (PUnit : Type) ⟶ ThomHomologySpec.T W.A 0 :=
    TopCat.ofHom (ContinuousMap.const _ (W.R.η 0 (OnePoint.some 0)))
  refine ⟨TopCat.of (PUnit : Type),w,0,0,rfl,rfl,h,J,g,P,moveFree P e he,
    Iso.refl _,Iso.refl _,𝟙 _,.unit _ .unit (fun _ => rfl),
    fun _ => W.unital.choose_spec.1,fun x => ?_,?_⟩
  · exact congrArg P.gen (e.symm_apply_eq.mpr (hp x).symm).symm
  · simp

lemma Tree.diagram {t : Tables W.A} {c}
    (hg : generators W.A W.R W.coord c t) (hb : blocks W.A W.R t)
    {a : Exp} {i : ℕ} {A Z : Co} {f : A ⟶ (W.g i).F} {p : A ⟶ Z}
    (h : Tree S a i A Z f p) : Diagram W t a i (weight a) f p := by
  induction h with
  | unit => simpa [weight] using Diagram.unit W t
  | mul _ _ ih ih' =>
    rw [add_weight]
    exact ih.mul hb ih'
  | gen j K h b M R q hq =>
    rw [show weight (Finsupp.single j 1) = j+1 by simp [weight]]
    obtain ⟨w,l,hl⟩ := TopCell.projective (j+1)
    letI := w
    let J := Incidence.geometry l.space
    obtain ⟨M',hM⟩ := projectiveCone B (j+1) l hl J h b
    obtain ⟨R'⟩ := freeAtLevel B (l.layer J) 0
    obtain ⟨q₀,hq₀,_⟩ := (S.U (j+2)).universal R'.F.obj (R'.gen.comp (l.collapse J))
    let q' : (S.U (j+2)).F ⟶ R'.F := ObjectProperty.homMk q₀
    have hq' (z) : eval q' 0 ((S.U (j+2)).gen z) =
        R'.gen (M'.fromCone (coneInclusion (inc b (j+1)) z)) := by
      exact (hq₀ z).trans (congrArg R'.gen (congrArg (fun u => BasedMap.hom u z) hM.symm))
    obtain ⟨v,hv⟩ := coneChange B M M' (S.U (j+2)) R R' q q' hq hq' T.N.F
    obtain ⟨P⟩ := freeAtLevel B (cw h (j+2)) 2
    obtain ⟨L⟩ := freeAtLevel B (l.layer J) 2
    obtain ⟨u,hu⟩ := shiftedFree T (cw h (j+2)) 1 0 (S.U (j+2)) P
    obtain ⟨z,hz⟩ := shiftedFree T (l.layer J) 1 0 R' L
    let g := inclStage (j+1) ≫ TopCat.ofHom
      (⟨W.coord.h,W.coord.h.continuous⟩ : C(RankOneSpec.P,W.A.level 1))
    refine ⟨CPstage (j+1),w,2*(j+2),2,by unfold deg; omega,rfl,l,J,g,P,L,
      u.symm,v ≪≫ D.mapIso z,u.inv ≫ (q' ▷ T.N.F) ≫ z.hom,
      .pos (a := oneWord (j+1)) (Hits.generator W.coord hg _),?_,?_,?_⟩
    · intro x
      erw [OrientedCapLayers.Words.comp,eval_inv u (hu (.inl x))]
      exact heq_of_eq (strictLine_eval S (j+2) x)
    · intro x
      erw [OrientedCapLayers.Words.comp,eval_inv u (hu (.inl x)),
        OrientedCapLayers.Words.comp,← tensorHom_id]
      change eval z.hom 2 (eval (q' ⊗ₘ 𝟙 T.N.F) 2
        (pair B _ _ 0 2 ((S.U (j+2)).gen (.inl x)) (OrientedCapLayers.Words.mark T))) = _
      erw [OrientedCapLayers.Words.induced B q' (𝟙 T.N.F) (a := 0) (b := 2),hq₀]
      exact hz _
    · simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,D.map_comp,Category.assoc]
      erw [← Category.assoc (D.map (q ▷ T.N.F)),hv]

open OrientedCapLayers.Words (len vec mark susp)
open OrientedThomContinuitySpec
lemma shifted_ext (T : Charts B G W) (i : ℕ) {X : TopCat.{0}} (h : Plus X)
    (P : Free 0 (obj h).val) (R : Free (len i 0) (obj h).val)
    {Z : Co} {f g : shifted T i P.F ⟶ Z}
    (e : ∀ x : X, eval f (len i 0) (vec B (OrientedCapLayers.Words.mark T) i P.F 0 (P.gen (.inl x))) =
      eval g (len i 0) (vec B (OrientedCapLayers.Words.mark T) i P.F 0 (P.gen (.inl x)))) : f = g := by
  obtain ⟨u,hu⟩ := shiftedFree T (obj h) i 0 P R
  apply (cancel_epi u.inv).mp
  apply ObjectProperty.hom_ext
  apply (R.universal Z.obj ((eval (u.inv ≫ g) _).comp R.gen)).unique _ (fun _ => rfl)
  rintro (x|⟨⟩)
  · change eval (u.inv ≫ f) _ (R.gen (.inl x)) = eval (u.inv ≫ g) _ (R.gen (.inl x))
    erw [OrientedCapLayers.Words.comp u.inv f,OrientedCapLayers.Words.comp u.inv g,eval_inv u (hu (.inl x))]
    exact e x
  · exact ((eval (u.inv ≫ f) _).comp R.gen).point_eq.trans
      ((eval (u.inv ≫ g) _).comp R.gen).point_eq.symm

lemma Carries.hit {A : Utower} {R : ThomRingSpec.Ring A} {t : Tables A}
    {i k : ℕ} {X : TopCat.{0}} {f : X ⟶ ThomHomologySpec.T A i}
    (hi : 0 < i) (a : ThomHomologySpec.Mono i k) (h : Carries R t i k a.val f) :
    Hits t hi a f := by
  obtain ⟨a,ha⟩ := a
  cases h with
  | unit => omega
  | pos h => exact h

lemma Diagram.column {E : H} {U : Homology.Theory.{0}} {i k : ℕ}
    {t : Tables W.A} {a : ThomHomologySpec.Mono i k} {A Z : Co}
    {f : A ⟶ (W.g i).F} {p : A ⟶ Z}
    (diagram : Diagram W t a.val i k f p) (hi : 0 < i)
    (c : Coordinates T E U i) (hc : Standard T c)
    {Y : H} (y : Y ⟶ E ⊗ D.obj A) (hy : IsIso (y ≫ E ◁ D.map p))
    (n : ℤ) {C₀ : Type} [AddCommGroup C₀] (e : C₀ ≃+ OrientedBasisSpec.pi G Y n) :
    GeometricColumn W.A i k U (rankGroup G W E i) c.proj n C₀
      (((G.pi n).map (y ≫ E ◁ D.map f)).hom.comp e.toAddMonoidHom) (t i k hi a) := by
  obtain ⟨X,w,s,m,hs,hm,h,J,g,P,L,u,v,b,hg,hf,hb,hp⟩ := diagram
  have em : m = len i 0 := by rw [len_eq,zero_add,hm]
  subst s
  clear hm
  subst m
  have hd : 0 < deg i k := by unfold deg; omega
  obtain ⟨cy⟩ := h.cyclic hd
  obtain ⟨R⟩ := freeAtLevel B (obj J.whole) 0
  obtain ⟨K⟩ := freeAtLevel B (h.layer J) 0
  obtain ⟨σ,hσ⟩ := shiftedFree T (obj J.whole) i 0 R P
  obtain ⟨τ,hτ⟩ := shiftedFree T (h.layer J) i 0 K L
  let F := (forget (W.A.level i)).comp (TheoriesSpec.plusMap
    (A := X) (X := ThomHomologySpec.T W.A i) g.hom)
  obtain ⟨d,hd₀,_⟩ := R.universal c.P.F.obj (c.P.gen.comp F)
  obtain ⟨q,hq,_⟩ := R.universal K.F.obj (K.gen.comp (h.collapse J))
  let d' : R.F ⟶ c.P.F := ObjectProperty.homMk d
  let q' : R.F ⟶ K.F := ObjectProperty.homMk q
  have hd' : (susp T.N.F i).map d' ≫ c.v.hom = σ.hom ≫ u.hom ≫ f := by
    apply shifted_ext T i J.whole R P
    intro x
    erw [OrientedCapLayers.Words.comp,OrientedCapLayers.Words.vec_natural B (OrientedCapLayers.Words.mark T) _ d',
      hd₀,OrientedCapLayers.Words.comp σ.hom,hσ]
    exact eq_of_heq ((hc (g x)).trans (hf x).symm)
  have hq' : (susp T.N.F i).map q' ≫ τ.hom = σ.hom ≫ b := by
    apply shifted_ext T i J.whole R P
    intro x
    erw [OrientedCapLayers.Words.comp,OrientedCapLayers.Words.vec_natural B (OrientedCapLayers.Words.mark T) _ q',
      hq,OrientedCapLayers.Words.comp σ.hom,hσ,hb]
    exact hτ _
  let z := y ≫ E ◁ D.map u.inv ≫ E ◁ D.map σ.inv
  refine c.column hi h.space J h.dim (h.below hd) h.above cy g.hom
    (Carries.hit hi a hg) R K d' q' hd₀ hq _ z ?_ ?_ n e
  · rw [← MonoidalCategory.whiskerLeft_comp,← D.map_comp,hd']
    simp [z,← MonoidalCategory.whiskerLeft_comp]
  · have eq : (z ≫ E ◁ D.map ((susp T.N.F i).map q')) ≫ E ◁ D.map τ.hom =
        (y ≫ E ◁ D.map p) ≫ E ◁ v.hom := by
      rw [Category.assoc,← MonoidalCategory.whiskerLeft_comp,← D.map_comp,hq']
      simp only [z,Category.assoc,← MonoidalCategory.whiskerLeft_comp,
        ← hp,D.map_comp]
      simp
    have : IsIso ((z ≫ E ◁ D.map ((susp T.N.F i).map q')) ≫ E ◁ D.map τ.hom) := by
      rw [eq]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (E ◁ D.map τ.hom)

end Realize

section Telescope
open JointGeometry.Telescope.Specs hiding Presentation
open OrientedCapLayersSpec
open ThomSpectra OrientedBasisSpec OrthogonalSpec OrientedThomContinuitySpec
open OrientedThomDoubleShift (start start_eval freeSpectrum_ext)
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} {S : StageSystem T}

lemma stage_iso (W : MU B) (i : ℕ) : IsIso (stageComparison W i) := by
  let g := W.g i
  let f := freeExtension (2*i) g.P (W.Y.property _) g.gen
  obtain ⟨u,hu,_⟩ := g.universal (approximation W.Y (2*i))
    (start (freeAt_stage _ (W.Y.property (2*i)) (2*i)))
  have : IsIso f := by
    refine ⟨u,?_,(g.universal g.P g.gen).unique ?_ (fun _ => rfl)⟩
    · apply ObjectProperty.hom_ext
      apply freeSpectrum_ext (W.Y.property _) (2*i)
      intro x
      exact (congrArg (u.hom.level (2*i)) (start_eval _ g.P _ g.gen x)).trans (hu x)
    · intro x
      exact (congrArg (f.hom.level (2*i)) (hu x)).trans (start_eval _ g.P _ g.gen x)
  have : IsIso (L.map g.compare) := convenientStableEquivalence.Q_inverts _ g.weak
  unfold stageComparison
  infer_instance

lemma canonicalExists (W : MU B) (t : Expected.tailStable.{0}) {i j : ℕ} (h : i ≤ j) :
    ∃ p, Canonical W h p := by
  have := stage_iso W i
  let a := (stages W.Y t).map (homOfLE
    (show (⟨i⟩ : OrientedThomRealizationSpec.J) ≤ ⟨j⟩ from h))
  refine ⟨B.res.functor.preimage (inv (stageComparison W i) ≫ a ≫ stageComparison W j),t,?_⟩
  erw [B.res.functor.map_preimage,IsIso.hom_inv_id_assoc]

lemma canonicalComp {i j k : ℕ} {h : i ≤ j} {l : j ≤ k}
    {p : level W i ⟶ level W j} {q : level W j ⟶ level W k}
    (hp : Canonical W h p) (hq : Canonical W l q) : Canonical W (h.trans l) (p ≫ q) := by
  obtain ⟨t,hp⟩ := hp
  obtain ⟨t',hq⟩ := hq
  refine ⟨t,?_⟩
  erw [B.res.functor.map_comp,← Category.assoc,hp,Category.assoc,hq,← Category.assoc,
    ← (stages W.Y t).map_comp]
  rfl

lemma canonicalUnique {i j : ℕ} {h : i ≤ j} {p q : level W i ⟶ level W j}
    (hp : Canonical W h p) (hq : Canonical W h q) : p = q := by
  obtain ⟨t,hp⟩ := hp
  obtain ⟨t',hq⟩ := hq
  have := stage_iso W i
  apply B.res.functor.map_injective
  exact (cancel_epi (stageComparison W i)).mp (hp.trans hq.symm)

lemma Canonical_id {i : ℕ} {h : i ≤ i} {push : level W i ⟶ level W i}
    (hp : Canonical W h push) : push = 𝟙 _ := by
  obtain ⟨t,ht⟩ := hp
  have := stage_iso W i
  apply B.res.functor.map_injective
  apply (cancel_epi (stageComparison W i)).mp
  erw [ht,B.res.functor.map_id,Category.comp_id]
  change (stages W.Y t).map (𝟙 (⟨i⟩ : OrientedThomRealizationSpec.J)) ≫ _ = _
  erw [(stages W.Y t).map_id,Category.id_comp]

/-- A single comparison works for arbitrary maps with invertible top
projection when the source rank is already the target rank. -/
lemma unpadded {t : Tables W.A} {c₀}
    (hg : generators W.A W.R W.coord c₀ t) (hb : blocks W.A W.R t)
    {E : H} {U : Homology.Theory.{0}} {i k : ℕ} (hi : 0 < i)
    (c : Coordinates T E U i) (hc : Standard T c)
    (a : ThomHomologySpec.Mono i k) {A P : H} {f : A ⟶ level W i} {p : A ⟶ P}
    (h : Source S a.val i A P f p) {Y : H} (y : Y ⟶ E ⊗ A)
    (hy : IsIso (y ≫ E ◁ p)) {push : level W i ⟶ level W i}
    (hp : Canonical W le_rfl push) (n : ℤ) {C₀ : Type} [AddCommGroup C₀]
    (e : C₀ ≃+ OrientedBasisSpec.pi G Y n) :
    GeometricColumn W.A i k U (rankGroup G W E i) c.proj n C₀
      (((G.pi n).map (y ≫ E ◁ f ≫ E ◁ push)).hom.comp e.toAddMonoidHom) (t i k hi a) := by
  obtain ⟨X,Z,b,q,z,tree,hz,iso⟩ := strictAction S h y hy
  have dh := tree.diagram hg hb
  rw [a.property.1] at dh
  rw [Canonical_id hp,MonoidalCategory.whiskerLeft_id,Category.comp_id,← hz]
  exact Diagram.column (a := a) dh hi c hc z iso n e

open OrientedCapLayers.Words (Co)

/-- The geometric problem for one structure map. A lift of the old
source to the new source need only respect the projection after localization. -/
def OneStep (W : MU B) (t : Tables W.A) : Prop :=
  ∀ {a : Exp} {i k : ℕ} {A Z : Co} {f : A ⟶ (W.g i).F} {p : A ⟶ Z},
    Diagram W t a i k f p →
    ∀ push, Canonical W (Nat.le_succ i) push →
    ∃ (A' Z' : Co) (f' : A' ⟶ (W.g (i+1)).F) (p' : A' ⟶ Z')
      (u : D.obj A ⟶ D.obj A') (v : D.obj Z ≅ D.obj Z'),
      Diagram W t a (i+1) k f' p' ∧
      u ≫ D.map f' = D.map f ≫ push ∧ u ≫ D.map p' = D.map p ≫ v.hom

lemma iterateSteps {t : Tables W.A} (step : OneStep W t)
    {a : Exp} {i j k : ℕ} {A Z : Co} {f : A ⟶ (W.g i).F} {p : A ⟶ Z}
    (d : Diagram W t a i k f p) (h : i ≤ j) (push : level W i ⟶ level W j)
    (hp : Canonical W h push) :
    ∃ (A' Z' : Co) (f' : A' ⟶ (W.g j).F) (p' : A' ⟶ Z')
      (u : D.obj A ⟶ D.obj A') (v : D.obj Z ≅ D.obj Z'),
      Diagram W t a j k f' p' ∧
      u ≫ D.map f' = D.map f ≫ push ∧ u ≫ D.map p' = D.map p ≫ v.hom := by
  induction j, h using Nat.le_induction with
  | base =>
    refine ⟨A,Z,f,p,𝟙 _,Iso.refl _,d,?_,?_⟩ <;> simp [Canonical_id hp]
  | succ j h ih =>
    obtain ⟨r,hr⟩ := canonicalExists W hp.choose h
    obtain ⟨s,hs⟩ := canonicalExists W hp.choose (Nat.le_succ j)
    obtain ⟨A',Z',f',p',u,v,d',hu,hv⟩ := ih r hr
    obtain ⟨A'',Z'',f'',p'',u',v',d'',hu',hv'⟩ := step d' s hs
    refine ⟨A'',Z'',f'',p'',u ≫ u',v ≪≫ v',d'',?_,?_⟩
    · rw [Category.assoc,hu',← Category.assoc,hu,Category.assoc,
        canonicalUnique (canonicalComp hr hs) hp]
    · rw [Category.assoc,hv',← Category.assoc,hv,Category.assoc,Iso.trans_hom]

end Telescope

open ThomSpectra OrientedBasisSpec OrthogonalSpec OrientedThomContinuitySpec
/-- Reduction of the full assertion to the geometric comparison for one
rank increase, before smashing with the coefficient spectrum. -/
theorem of_oneStep
    (step : ∀ [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
      [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
      [D.Braided] (B : Presentation) (G : Grading) (W : MU B) (T : Charts B G W),
      B.coherent → ∀ (S : OrientedCapLayersSpec.StageSystem T) (t : Tables W.A) e g,
        fiberClass W.A W.R W.coord t e g → presentation W.A W.R t W.maps e g →
        OneStep W t) :
    OrientedThomRealizationSpec.calculation := by
  intro _ _ _ _ _ _ _ B G W T coh E r _ S t c _ hg hb hf U hU i hi
  obtain ⟨e,g,he,hp⟩ := hf
  obtain ⟨C₁,hC,hred⟩ := comparisonExists T hU i hi
  refine ⟨rankPlus W.A i,C₁.proj,hred,?_⟩
  intro k a n A P f p tree y hy push hpush eqv
  obtain ⟨X,Z,b,q,z,hb₀,hz,iso⟩ := strictAction S tree (act r y) hy
  have d := hb₀.diagram hg hb
  rw [a.property.1] at d
  obtain ⟨X',Z',b',q',u,v,d',hu,hv⟩ :=
    iterateSteps (step B G W T coh S t e g he hp) d a.property.2 push hpush
  have is : IsIso ((z ≫ E ◁ u) ≫ E ◁ D.map q') := by
    rw [Category.assoc,← MonoidalCategory.whiskerLeft_comp,hv,
      MonoidalCategory.whiskerLeft_comp,← Category.assoc]
    infer_instance
  have m : (z ≫ E ◁ u) ≫ E ◁ D.map b' = act r y ≫ E ◁ f ≫ E ◁ push := by
    rw [Category.assoc,← MonoidalCategory.whiskerLeft_comp,hu,
      MonoidalCategory.whiskerLeft_comp,← Category.assoc,hz,Category.assoc]
  rw [← m]
  exact Diagram.column (a := a) d' hi C₁ hC _ is n eqv

section Padding
variable {A : Utower} {R : ThomRingSpec.Ring A} {t : Tables A}
    {i k : ℕ} {X : TopCat.{0}} {a : Exp}
    {f : X ⟶ ThomHomologySpec.T A i} {c : RankOneSpec.Coordinate A R}
    {d : StructureMaps A} {e : LineSpaces.CP ≃ₜ ThomHomologySpec.Sphere}
    {g : HZ ThomHomologySpec.Plane 2}

/-- In all ranks the same operation on the actual finite-space map
represents the padded integral column. This includes a product of unit
nodes at rank zero. -/
lemma Carries.pad (hc : Carries R t i k a f)
    (he : fiberClass A R c t e g) (hd : RankOneSpec.Stage A R d)
    (hp : presentation A R t d e g) :
    ∃ q : C(LineSpaces.CP × A.level i, suspension (suspension (A.level i))),
      quotientChart e (A.level i) q ∧
      Carries R t (i+1) k a (productMap (𝟙 ThomHomologySpec.Plane) f ≫
        TopCat.ofHom q ≫ TopCat.ofHom (d i).hom) := by
  cases hc with
  | unit f x hf =>
    obtain ⟨q,hq,_,hit⟩ := initialPad he d hd
    refine ⟨q,hq,?_⟩
    refine (Carries.pos (R := R) hit).lift rfl
      (TopCat.ofHom (⟨fun p => (p,x),continuous_id.prodMk continuous_const⟩ :
        C(LineSpaces.CP,LineSpaces.CP × X))) ?_ (by omega)
    intro p
    change R.act (Equiv.refl (Fin 1)) (d 0 (q (p,f x))) = _
    erw [R.id,hf]
    rfl
  | @pos i k f a hi h =>
    let w : ThomHomologySpec.Mono (i+1) k :=
      ⟨a.val,a.property.1,a.property.2.trans (Nat.le_succ i)⟩
    obtain ⟨q,hq,hit⟩ := h.pad hp w rfl
    exact ⟨q,hq,.pos hit⟩

end Padding

section Plane
open P202.Cellular IncidenceSpec Cohomology
open scoped OnePoint
variable {X : Type} [TopologicalSpace X] {e : LineSpaces.CP ≃ₜ ThomHomologySpec.Sphere}

abbrev twice (K : BasedSpace.{0}) := suspension (suspension K)

/-- Applying the plane chart to a collapse adds exactly the infinity
slice to the inverse image of the basepoint. -/
lemma CollapseMap.plane {s : X → Prop} {K : BasedSpace.{0}} {f : C(X,K)}
    (hf : CollapseMap s K f) {q : C(LineSpaces.CP × K,twice K)}
    (hq : quotientChart e K q) :
    ∃ u : C(LineSpaces.CP × X,twice K),
      CollapseMap (fun z => z.1 = e.symm ∞ ∨ s z.2) (twice K) u ∧
        ∀ p x, u (p,x) = q (p,f x) := by
  obtain ⟨onto,base,inj⟩ := OrientedThomPlaneQuotient.fibers e K q hq
  let u : C(LineSpaces.CP × X,twice K) :=
    ⟨fun z => q (z.1,f z.2),q.continuous.comp
      (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩
  have ker (p : LineSpaces.CP) (x : X) :
      u (p,x) = (twice K).point ↔ p = e.symm ∞ ∨ s x :=
    (base p (f x)).trans (or_congr Iff.rfl (hf.base x))
  refine ⟨u,⟨fun z => ker z.1 z.2,?_,?_⟩,fun _ _ => rfl⟩
  · rintro ⟨p,x⟩ ⟨r,y⟩ h ne
    have nw := mt (ker p x).mp ne
    have ny := mt (ker r y).mpr (fun z => nw (h.trans z))
    have eq : (p,f x) = (r,f y) := inj
      ⟨fun e => ne (.inl e),fun e => ne (.inr ((hf.base x).mp e))⟩
      ⟨fun e => ny (.inl e),fun e => ny (.inr ((hf.base y).mp e))⟩ h
    exact Prod.ext (Prod.mk.inj eq).1
      (hf.sep x y (Prod.mk.inj eq).2 (fun e => ne (.inr e)))
  · intro z ne
    obtain ⟨⟨p,y⟩,rfl⟩ := onto z
    obtain ⟨x,hx⟩ := hf.onto y (fun e => ne ((base p y).mpr (Or.inr e)))
    exact ⟨(p,x),congrArg (fun a => q (p,a)) hx⟩

/-- The suspension of the old top quotient is the new top quotient,
with the same chart used in the integral transition. -/
lemma TopCell.plane [CWStructure X] {s : ℕ} (h : TopCell X s) (J : Geometry h.space)
    (hv : {e.symm ∞} = Set.range (Projective.inclusion (K := ℂ) (Nat.le_succ 0)))
    {q : C(LineSpaces.CP × (h.layer J).val,twice (h.layer J).val)}
    (hq : quotientChart e (h.layer J).val q) :
    ∃ w : CWStructure (LineSpaces.CP × X), let := w
      ∃ (l : TopCell (LineSpaces.CP × X) (2+s)) (L : Geometry l.space)
        (r : twice (h.layer J).val ≃ₜ (l.layer L).val),
        r (twice (h.layer J).val).point = (l.layer L).val.point ∧
        ∀ p x, r (q (p,h.face J x)) = l.face L (p,x) := by
  obtain ⟨w,k,hk⟩ := TopCell.projective 0
  let := w
  have pred : sk k.space (((2 : ℕ) : ℤ)-1) = {e.symm ∞} := hk.trans hv.symm
  obtain ⟨w',l,hl⟩ := k.product h
  let := w'
  let L := Incidence.geometry l.space
  have := l.compact
  have := l.layer_haus L
  have : T2Space (twice (h.layer J).val) := by
    let := (OrientedThomPlaneQuotient.doubleCW (h.layer J)).2.some.val
    exact CWStructure.hausdorff
  obtain ⟨u,hu,eq⟩ := (h.face_spec J).plane hq
  have hf : CollapseMap (fun z => z.1 = e.symm ∞ ∨ z.2 ∈ sk h.space ((s : ℤ)-1))
      (l.layer L).val (l.face L) := by
    have a : (fun z : LineSpaces.CP × X => z ∈ sk l.space (((2+s : ℕ) : ℤ)-1)) =
        (fun z => z.1 = e.symm ∞ ∨ z.2 ∈ sk h.space ((s : ℤ)-1)) := by
      funext z
      exact propext ((hl z).trans (or_congr (by rw [pred]; rfl) Iff.rfl))
    rw [← a]
    exact l.face_spec L
  obtain ⟨r,hr,hr'⟩ := hu.identify hf
  exact ⟨w',l,L,r,hr,fun p x => (congrArg r (eq p x).symm).trans (hr' (p,x))⟩

end Plane

section Lift
open OrientedCapLayersSpec Cohomology
open OrientedCapLayers.Words (Co eval)
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W}

lemma liftBased {X Y : BasedSpace.{0}} {n : ℕ} (P : OrientedBasisSpec.Free n X) (R : OrientedBasisSpec.Free n Y)
    (a : BasedMap X Y) :
    ∃ b : P.F ⟶ R.F, ∀ x, eval b n (P.gen x) = R.gen (a x) := by
  obtain ⟨b,hb,_⟩ := P.universal R.F.obj (R.gen.comp a)
  exact ⟨ObjectProperty.homMk b,hb⟩

lemma liftThom (W : MU B) (i : ℕ) {X : BasedSpace.{0}} (P : OrientedBasisSpec.Free (2*i) X)
    (g : BasedMap X (W.A.level i)) :
    ∃ f : P.F ⟶ (W.g i).F, ∀ x, eval f (2*i) (P.gen x) = thomPoint W i (g x) := by
  obtain ⟨R,u,hu⟩ := generatorChart (W.g i) (W.A.level i) (W.h i).1 rfl
  obtain ⟨b,hb⟩ := liftBased P R g
  refine ⟨b ≫ u.hom,fun x => ?_⟩
  erw [OrientedCapLayers.Words.comp,hb]
  exact eq_of_heq (hu _)

lemma evalPlus {X : Type} [TopologicalSpace X] {n : ℕ}
    (P : OrientedBasisSpec.Free n (TopCell.plus X)) {Z : Co} (b : P.F ⟶ Z)
    (g : BasedMap (TopCell.plus X) (Z.obj.val.level n))
    (h : ∀ x : X, eval b n (P.gen (.inl x)) = g (.inl x)) :
    ∀ x, eval b n (P.gen x) = g x := by
  rintro (x|⟨⟩)
  · exact h x
  · exact ((eval b n).comp P.gen).point_eq.trans g.point_eq.symm

lemma thomBased (W : MU B) (i : ℕ) :
    ∃ g : BasedMap (W.A.level i) ((W.g i).F.obj.val.level (2*i)),
      ∀ x, g x = thomPoint W i x := by
  obtain ⟨R,u,hu⟩ := generatorChart (W.g i) (W.A.level i) (W.h i).1 rfl
  exact ⟨(eval u.hom _).comp R.gen,fun x => eq_of_heq (hu x)⟩

/-- Form the two shifted arrows together. Their comparison with the old
arrows uses a common source isomorphism. -/
lemma shiftArrows (coh : B.coherent) (S : StageSystem T) (i : ℕ) (K Z : CW.{0})
    (P : OrientedBasisSpec.Free (2*i) K.val) (R : OrientedBasisSpec.Free (2*i) Z.val)
    (P' : OrientedBasisSpec.Free (2*(i+1)) (twice K.val))
    (R' : OrientedBasisSpec.Free (2*(i+1)) (twice Z.val))
    (g : BasedMap K.val (W.A.level i)) (a : BasedMap K.val Z.val)
    (f : P.F ⟶ (W.g i).F) (b : P.F ⟶ R.F)
    (hf : ∀ x, eval f (2*i) (P.gen x) = thomPoint W i (g x))
    (hb : ∀ x, eval b (2*i) (P.gen x) = R.gen (a x))
    (push : level W i ⟶ level W (i+1)) (hp : Canonical W (Nat.le_succ i) push) :
    ∃ (u : D.obj P.F ≅ D.obj P'.F) (v : D.obj R.F ≅ D.obj R'.F)
      (f' : P'.F ⟶ (W.g (i+1)).F) (b' : P'.F ⟶ R'.F),
      (∀ x, eval f' (2*(i+1)) (P'.gen x) =
        thomPoint W (i+1) (W.maps i (suspMap (suspMap g) x))) ∧
      (∀ x, eval b' (2*(i+1)) (P'.gen x) = R'.gen (suspMap (suspMap a) x)) ∧
      u.hom ≫ D.map f' = D.map f ≫ push ∧ u.hom ≫ D.map b' = D.map b ≫ v.hom := by
  obtain ⟨u,v,top,step⟩ := OrientedThomDoubleShift.comparison B G W T coh S i hp.choose K Z P R P' R'
  obtain ⟨f',hf'⟩ := liftThom W (i+1) P' ((W.maps i).comp (suspMap (suspMap g)))
  obtain ⟨b',hb'⟩ := liftBased P' R' (suspMap (suspMap a))
  exact ⟨u,v,f',b',hf',hb',step g f f' hf hf' push hp,top a b b' hb hb'⟩

lemma planeLift (coh : B.coherent) (S : StageSystem T) {t : Tables W.A} {e g}
    (he : fiberClass W.A W.R W.coord t e g)
    (X : IncidenceSpec.FinCW.{0}) (hk : IsObject (TopCell.plus X.X))
    (hj : IsObject (TopCell.plus (LineSpaces.CP × X.X))) (i : ℕ)
    {q : C(LineSpaces.CP × TopCell.plus X.X,twice (TopCell.plus X.X))}
    (hq : quotientChart e (TopCell.plus X.X) q)
    (P : OrientedBasisSpec.Free (2*i) (TopCell.plus (LineSpaces.CP × X.X)))
    (R : OrientedBasisSpec.Free (2*i) (twice (TopCell.plus X.X))) :
    ∃ (d : P.F ⟶ R.F) (s : D.obj R.F ⟶ D.obj P.F),
      (∀ p x, eval d (2*i) (P.gen (.inl (p,x))) = R.gen (q (p,.inl x))) ∧
      s ≫ D.map d = 𝟙 _ := by
  obtain ⟨d,hd⟩ := liftBased P R (OrientedThomPlaneSection.projection (X := X.X) q)
  have h (p : LineSpaces.CP) (x : X.X) :
      eval d (2*i) (P.gen (.inl (p,x))) = R.gen (q (p,.inl x)) := hd _
  obtain ⟨s,hs⟩ := OrientedThomPlaneSection.splitting B G W T coh S t e g he X hk hj
    (OrientedThomPlaneQuotient.doubleCW ⟨_,hk⟩) q hq i P R d h
  exact ⟨d,s,h,hs⟩

/-- Precompose both arrows with the plane quotient. The section cancels
that quotient in the stable category. -/
lemma cancelPlane {P P' A X Y : Co}
    (u : D.obj P ≅ D.obj P') (d : A ⟶ P') (s : D.obj P' ⟶ D.obj A)
    (hs : s ≫ D.map d = 𝟙 _) (f : P' ⟶ X) (b : P' ⟶ Y) :
    ∃ w : D.obj P ⟶ D.obj A,
      w ≫ D.map (d ≫ f) = u.hom ≫ D.map f ∧
      w ≫ D.map (d ≫ b) = u.hom ≫ D.map b := by
  refine ⟨u.hom ≫ s,?_,?_⟩ <;>
    rw [D.map_comp,Category.assoc,← Category.assoc s,hs,Category.id_comp]

/-- Pad by a projective line and use the same quotient chart in the
ordinary column, the structure map, and the top cell. -/
theorem oneStep (coh : B.coherent) (S : StageSystem T) {t : Tables W.A} {e g}
    (he : fiberClass W.A W.R W.coord t e g)
    (hp : presentation W.A W.R t W.maps e g) : OneStep W t := by
  intro a i k A Z f p diagram push hpush
  obtain ⟨X,w,m,n,hm,hn,h,J,y,P,R,u,v,b,hy,hf,hb,hz⟩ := diagram
  subst n
  obtain ⟨qY,hY,hy'⟩ := hy.pad he W.stage hp
  let K : CW.{0} := ⟨TopCell.plus X,J.whole⟩
  let L := h.layer J
  obtain ⟨q,hq⟩ := OrientedThomPlaneQuotient.chartExists e K.val
  obtain ⟨r,hr⟩ := OrientedThomPlaneQuotient.chartExists e L.val
  have pred := OrientedThomPlaneQuotient.predecessor W.A W.R W.coord t e g he
  obtain ⟨w',l,J',z,hz₀,hz₁⟩ := h.plane J pred hr
  let := w'
  obtain ⟨P'⟩ := freeAtLevel B ⟨_,OrientedThomPlaneQuotient.doubleCW K⟩ (2*(i+1))
  obtain ⟨R'⟩ := freeAtLevel B ⟨_,OrientedThomPlaneQuotient.doubleCW L⟩ (2*(i+1))
  obtain ⟨M⟩ := freeAtLevel B ⟨_,J'.whole⟩ (2*(i+1))
  obtain ⟨d,s,hd,hs⟩ := planeLift coh S he h.space J.whole J'.whole (i+1) hq M P'
  let F := (forget (W.A.level i)).comp (TheoriesSpec.plusMap
    (A := X) (X := ThomHomologySpec.T W.A i) y.hom)
  obtain ⟨c,hc⟩ := thomBased W i
  have hf₀ (x) : eval (u.hom ≫ f) (2*i) (P.gen x) = thomPoint W i (F x) := by
    rw [← hc]
    refine evalPlus P (u.hom ≫ f) (c.comp F) (fun x => ?_) x
    exact (eq_of_heq (hf x)).trans (hc _).symm
  have hb₀ := evalPlus P b (R.gen.comp (h.collapse J)) hb
  obtain ⟨U,V,f',b',hf',hb',hF,hB⟩ :=
    shiftArrows coh S i K L P R P' R' F (h.collapse J) (u.hom ≫ f) b hf₀ hb₀ push hpush
  obtain ⟨w₀,hw₁,hw₂⟩ := cancelPlane U d s hs f' b'
  refine ⟨M.F,R'.F,d ≫ f',d ≫ b',D.map u.inv ≫ w₀,v ≪≫ V,?_,?_,?_⟩
  · refine ⟨productSpace ThomHomologySpec.Plane X,w',2+m,2*(i+1),
      by unfold deg at *; omega,rfl,l,J',_,M,moveFree R' z hz₀,Iso.refl _,Iso.refl _,
      d ≫ b',hy',?_,?_,?_⟩
    · rintro ⟨p,x⟩
      rw [Iso.refl_hom,Category.id_comp]
      erw [OrientedCapLayers.Words.comp,hd,hf',
        OrientedThomPlaneQuotient.natural e _ _ _ _ hq hY F]
      exact HEq.rfl
    · rintro ⟨p,x⟩
      erw [OrientedCapLayers.Words.comp,hd,hb',
        OrientedThomPlaneQuotient.natural e _ _ _ _ hq hr (h.collapse J)]
      exact congrArg R'.gen (z.symm_apply_eq.mpr (hz₁ p x).symm).symm
    · simp
  · rw [Category.assoc,hw₁,hF,D.map_comp]
    simp
  · rw [Category.assoc,hw₂,hB,← hz,D.map_comp]
    simp

end Lift

theorem calculation : OrientedThomRealizationSpec.calculation := by
  apply of_oneStep
  intro _ _ _ _ _ _ _ B G W T coh S t e g he hp
  exact oneStep coh S he hp

end IndexGeometry.TOP05.OrientedThomRealization
