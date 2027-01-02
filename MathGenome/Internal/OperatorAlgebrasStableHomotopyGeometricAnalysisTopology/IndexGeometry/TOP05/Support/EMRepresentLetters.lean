import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Linearize
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresentLetters
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open JointGeometry.Spectra.Specs P202Specs.RelativeSingularChains
open scoped Simplicial
namespace IndexGeometry.TOP05.EMLetters
open EMRepresentSpec EMLettersSpec LinearizeSpec OrdinarySpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

theorem exists_letter : EMLettersSpec.exists_letter.{u} := by
  intro A _ n a
  refine ⟨⟨⟨fun x => symb A n x a, ?_⟩, ?_⟩, fun _ => rfl⟩
  · have h : Continuous (fun x : S.{u} n => (x,(K A n).point) : S n → Linearize.T n × K A n) :=
      continuous_id.prodMk continuous_const
    apply ((Linearize.addSymbol_cont A n a).comp h).congr
    exact fun x => add_zero (symb A n x a)
  · exact DFunLike.congr_fun (Linearize.symbol_base A (S n).point) a

open Topology Set Metric
open private openCell_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

lemma cells_of_vertex (X : BasedSpace.{u}) [T2Space X] (h : Linearize.Vertex X) :
    Nonempty (Spaces.basedCells X) := by
  obtain ⟨c,j,hj⟩ := h
  let Y : BasedCW.{u} := ⟨X, inferInstanceAs (T2Space X), c, ⟨j,hj⟩⟩
  refine ⟨JointGeometry.SpaceCofibers.cwStructure Y, j, ?_⟩
  exact (openCell_eq Y 0 j).symm ▸ hj

variable {T : SSet.{u}} {n : ℕ} (A : Type u) [AddCommGroup A]
  (p : LinearizeSpec.pt ⟶ T) (h : realization T p ≃ₜ S n)
open Linearize (sphereHomeo sphereStep orientedCube)
def modelHomeo (hp : h (realization T p).point = (S n).point) :
    SSet.toTop.obj (Linearize.Real.A A p) ≃ₜ K A n :=
  (Linearize.Real.homeo A p).trans
    { toFun := Linearize.linearMap A h h.continuous hp
      invFun := Linearize.linearMap A h.symm h.symm.continuous (h.symm_apply_eq.mpr hp.symm)
      left_inv := Linearize.push_cancel A h hp
      right_inv := Linearize.push_cancel A h.symm (h.symm_apply_eq.mpr hp.symm)
      continuous_toFun := (Linearize.linearMap A h h.continuous hp).hom.continuous
      continuous_invFun := (Linearize.linearMap A h.symm h.symm.continuous
        (h.symm_apply_eq.mpr hp.symm)).hom.continuous }

theorem cells : EMLettersSpec.cells.{u} := by
  intro B _ m
  cases m with
  | zero =>
    have : DiscreteTopology (K B 0) := (Linearize.levelZero B).1
    exact cells_of_vertex _ ⟨CWComplex.ofDiscreteTopology,⟨(K B 0).point,mem_univ _⟩,
      0,mem_ball_self zero_lt_one,rfl⟩
  | succ k =>
    obtain ⟨U,q,x,_,_,_,_,_,e,he,_⟩ :=
      OrientedSphereModel.model sphereHomeo.{u} (fun j => (sphereStep j).point_eq)
        orientedCube (fun _ => rfl) (fun _ _ => rfl)
        k (Linearize.Simplex.chart (k+1)) Linearize.Simplex.chart_boundary
    let g := modelHomeo B q e he
    let V := Linearize.Real.A B q
    let v : V _⦋0⦌ := SSet.yonedaEquiv (Linearize.Real.zeroMap B q)
    let Y := JointGeometry.EMSpaces.basedRealization (X := V) v
    have : T2Space (SSet.toTop.obj V) := Y.hausdorff
    have : T2Space (K B (k+1)) := g.t2Space
    obtain ⟨j,z,hz,hj⟩ := Y.pointCell
    refine cells_of_vertex _ ⟨Linearize.transportCW Y.cells g,j,z,hz,?_⟩
    refine (congrArg g hj).trans ?_
    have eq : Y.point = (Linearize.Real.realizedSpace B q).point := by
      change atSimplex V _ v _ = atSimplex V _ v _
      exact congrArg (atSimplex V _ v) (Subsingleton.elim _ _)
    exact (congrArg g eq).trans
      (((Linearize.linearMap B e e.continuous he).comp (Linearize.Real.fromReal B q)).point_eq)

variable {C : Type u} [AddCommGroup C]
abbrev dual (D : Ch.{u}) (C : Type u) [AddCommGroup C] := (contra C).obj (op D)
abbrev pre {D E : Ch.{u}} (f : D ⟶ E) (C : Type u) [AddCommGroup C] :=
  (contra C).map f.op

/-- A cohomology class trivial after pullback has a coboundary representative there.
Precomposing further with a chain map zero in the preceding degree kills this
coboundary even as a cochain. -/
lemma vanish {D E F : Ch.{u}} (g : D ⟶ E) (f : E ⟶ F) (i j : ℤ)
    (hj : (ComplexShape.up ℤ).prev i = j) (hg : g.f j = 0)
    (z : (dual F C).cycles i)
    (hz : homologyMap (pre f C) i ((dual F C).homologyπ i z) = 0) :
    (pre (g ≫ f) C).f i ((dual F C).iCycles i z) = 0 := by
  let M := dual E C
  let b := cyclesMap (pre f C) i z
  have hb : M.homologyπ i b = 0 := by
    change (cyclesMap (pre f C) i ≫ M.homologyπ i) z = 0
    rw [← homologyπ_naturality]
    exact hz
  have hg' : (pre g C).f j = 0 := by
    ext a
    apply LinearMap.ext
    intro x
    change (show E.X j →ₗ[ℤ] C from a) (g.f j x) = 0
    rw [hg]
    exact map_zero _
  have hd : M.d j i ≫ (pre g C).f i = 0 := by
    rw [← Hom.comm,hg',zero_comp]
  have he : M.homologyπ i ≫ M.homologyι i ≫ M.descOpcycles ((pre g C).f i) j hj hd =
      M.iCycles i ≫ (pre g C).f i := by
    rw [← Category.assoc,homology_π_ι,Category.assoc,p_descOpcycles]
  unfold pre
  rw [op_comp,Functor.map_comp,comp_f]
  change ((dual F C).iCycles i ≫ (pre f C).f i ≫ (pre g C).f i) z = 0
  rw [← Category.assoc,← cyclesMap_i,Category.assoc,← he]
  change (M.homologyι i ≫ _) (M.homologyπ i b) = 0
  rw [hb,map_zero]

open P202Specs.SingularChains
abbrev raw := Ordinary.R.{u} ⋙ (degreeEmbedding 0).extendFunctor (ModuleCat.{u} ℤ)
def cmp (U : SSet.{u}) : raw.obj U ⟶ sing.obj (SSet.toTop.obj U) :=
  extendMap (Ordinary.R.map (sSetTopAdj.unit.app U)) (degreeEmbedding 0)

/-- The integral comparison is a homotopy equivalence of free chain complexes,
so dualization works for every abelian coefficient group. -/
lemma cmp_iso (U : SSet.{u}) (C : Type u) [AddCommGroup C] :
    QuasiIso (pre (cmp U) C) := by
  let i : KTheoryFoundations.TopologyModelSpec.normalizedIntegralChains.{u} ⟶ Ordinary.R :=
    Functor.whiskerLeft Ordinary.L (AlgebraicTopology.inclusionOfMooreComplex _)
  have hi (X : SSet.{u}) : QuasiIso (i.app X) :=
    AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.quasiIso_hom
  have := KTheoryFoundations.SimplicialHomology.quasiIso_unit_integral U
  have hg : QuasiIso (Ordinary.R.map (sSetTopAdj.unit.app U)) := by
    apply (quasiIso_iff_comp_left (i.app U) _).mp
    rw [← i.naturality]
    infer_instance
  have := Ordinary.rawProjective ((𝟭 SSet).obj U)
  have := Ordinary.rawProjective ((SSet.toTop ⋙ TopCat.toSSet).obj U)
  have he := (ChainComplex.quasiIso_iff_of_projective _).mp hg
  obtain ⟨e,heq⟩ := (homotopyEquivalences_extendMap_iff _ (degreeEmbedding 0)).mpr he
  unfold cmp
  rw [← heq]
  exact (Ordinary.isoOfEquiv e C).2
open private sectionOfRetract from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary

abbrev pr (X : BasedSpace.{u}) := projection sing (SmashSpec.pt X)

lemma inject_pr (X : BasedSpace.{u}) (i : ℤ) (C : Type u) [AddCommGroup C] :
    Function.Injective (homologyMap (pre (pr X) C) i) := by
  let P := SmashSpec.pt X
  let s : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)
  have hs : P.inclusion ≫ s = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (show x.val = X.point from x.property).symm
  obtain ⟨r,hr,_⟩ := sectionOfRetract P s hs
  suffices e : homologyMap (pre (pr X) C) i ≫ homologyMap (pre r C) i = 𝟙 _ from
    Function.LeftInverse.injective (g := homologyMap (pre r C) i)
      (fun x => ConcreteCategory.congr_hom e x)
  unfold pre
  rw [← homologyMap_comp,← Functor.map_comp,← op_comp]
  unfold pr
  rw [hr,op_id,CategoryTheory.Functor.map_id,homologyMap_id]

lemma raw_ext {U V : SSet.{u}} {D : ModuleCat.{u} ℤ}
    (b : (raw.obj V).X (n : ℤ) ⟶ D)
    (hb : ∀ v : V _⦋n⦌, ∃ (a : U ⟶ V) (t : U _⦋n⦌),
      a.app _ t = v ∧ (raw.map a).f (n : ℤ) ≫ b = 0) : b = 0 := by
  have hn : (degreeEmbedding 0).f n = (n : ℤ) := by change (0 : ℤ) + n = n; omega
  let e := (Ordinary.R.obj V).extendXIso _ hn
  apply (cancel_epi e.inv).mp
  rw [comp_zero]
  apply ModuleCat.hom_ext
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (V _⦋n⦌ →₀ ℤ)).ext
  intro v
  obtain ⟨a,t,rfl,ha⟩ := hb v
  change (extendMap (Ordinary.R.map a) (degreeEmbedding 0)).f _ ≫ b = 0 at ha
  rw [extendMap_f _ _ hn,Category.assoc,Category.assoc] at ha
  have hh := (cancel_epi ((Ordinary.R.obj U).extendXIso _ hn).hom).mp
    (ha.trans (comp_zero.symm))
  have he := ConcreteCategory.congr_hom hh (Finsupp.single t 1)
  rw [ConcreteCategory.comp_apply] at he
  change (e.inv ≫ b) (Finsupp.mapDomain (a.app _) (Finsupp.single t 1)) = 0 at he
  rw [Finsupp.mapDomain_single] at he
  exact he

/-- Detection by simplicial maps covering all simplices in degree n.
The sphere comparison g lands in relative chains. At the target we work
absolutely, using the split projection to recover relative cohomology. -/
lemma detect_raw {U V : SSet.{u}} (j : ℤ) (hj : (ComplexShape.up ℤ).prev (n : ℤ) = j)
    (g : raw.obj U ⟶ red (S n)) (hg : g.f j = 0)
    (r : raw.obj V ⟶ sing.obj (K A n).space) (hr : QuasiIso (pre r C))
    (cover : ∀ v : V _⦋n⦌, ∃ (a : U ⟶ V) (t : U _⦋n⦌) (c : A)
      (f : BasedMap (S n) (K A n)), IsLetter c f ∧ a.app _ t = v ∧
        raw.map a ≫ r ≫ pr (K A n) = g ≫ OrdinarySpec.push f)
    (x : H (K A n) C n)
    (hx : ∀ c f, IsLetter c f → pullH f C n x = 0) : x = 0 := by
  let F := red (K A n)
  let i := (n : ℤ)
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((dual F C).homologyπ i)).mp inferInstance x
  let s := r ≫ pr (K A n)
  let b := (pre s C).f i ((dual F C).iCycles i z)
  have hb : ModuleCat.ofHom (show (raw.obj V).X i →ₗ[ℤ] C from b) = 0 := by
    apply raw_ext (U := U)
    intro v
    obtain ⟨a,t,c,f,hf,ht,ha⟩ := cover v
    refine ⟨a,t,ht,?_⟩
    have eq := vanish g (OrdinarySpec.push f) i j hj hg z (hx c f hf)
    rw [← ha] at eq
    exact ModuleCat.hom_ext eq
  have hz : cyclesMap (pre s C) i z = 0 := by
    apply (ModuleCat.mono_iff_injective ((dual (raw.obj V) C).iCycles i)).mp inferInstance
    rw [map_zero]
    change (cyclesMap (pre s C) i ≫ _) z = _
    rw [cyclesMap_i]
    exact congrArg ModuleCat.Hom.hom hb
  have he : homologyMap (pre s C) i ((dual F C).homologyπ i z) = 0 := by
    change ((dual F C).homologyπ i ≫ _) z = _
    rw [homologyπ_naturality,ConcreteCategory.comp_apply,hz,map_zero]
  have hi := (quasiIsoAt_iff_isIso_homologyMap (pre r C) i).mp (hr.quasiIsoAt i)
  apply inject_pr (K A n) i C
  apply (ModuleCat.mono_iff_injective (homologyMap (pre r C) i)).mp inferInstance
  rw [map_zero,map_zero]
  unfold pre s at he
  rw [op_comp,Functor.map_comp,homologyMap_comp] at he
  exact he

lemma cmp_nat {U V : SSet.{u}} (a : U ⟶ V) :
    raw.map a ≫ cmp V = cmp U ≫ sing.map (SSet.toTop.map a) := by
  let E := (degreeEmbedding 0).extendFunctor (ModuleCat.{u} ℤ)
  change E.map (Ordinary.R.map a) ≫ E.map (Ordinary.R.map (sSetTopAdj.unit.app V)) =
    E.map (Ordinary.R.map (sSetTopAdj.unit.app U)) ≫
      E.map (Ordinary.R.map (TopCat.toSSet.map (SSet.toTop.map a)))
  rw [← E.map_comp,← E.map_comp,← Ordinary.R.map_comp,← Ordinary.R.map_comp]
  exact E.congr_map (Ordinary.R.congr_map (sSetTopAdj.unit.naturality a))

abbrev topMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e

def constStar : T ⟶ T where
  app i := ↾fun _ => star p i
  naturality _ _ a := ConcreteCategory.hom_ext _ _ fun _ => (Linearize.star_map p a).symm

/-- Below the top cell the constant simplicial endomorphism acts as the identity.
After passage to relative chains the same endomorphism acts by zero. -/
lemma sphere_low (hp : h (realization T p).point = (S n).point)
    (k : ℕ) (hl : ∀ t : T _⦋k⦌, t = star p _) :
    (cmp T ≫ sing.map (topMap h) ≫ pr (S n)).f (k : ℤ) = 0 := by
  have hk : (degreeEmbedding 0).f k = (k : ℤ) := by change (0 : ℤ) + k = k; omega
  have hm : (raw.map (constStar p)).f (k : ℤ) = 𝟙 _ := by
    change (extendMap (Ordinary.R.map (constStar p)) (degreeEmbedding 0)).f _ = _
    rw [extendMap_f _ _ hk]
    have he : (Ordinary.R.map (constStar p)).f k = 𝟙 _ := by
      change (finsuppFunctor ℤ ℤ).map ((constStar p).app (op ⦋k⦌)) = _
      refine Eq.trans ?_ ((finsuppFunctor ℤ ℤ).map_id (T _⦋k⦌))
      exact Functor.congr_map _ (ConcreteCategory.hom_ext _ _ fun t => (hl t).symm)
    rw [he,Category.id_comp,Iso.hom_inv_id]
    rfl
  let P := SmashSpec.pt (S.{u} n)
  let d : SSet.toTop.obj T ⟶ P.sub :=
    TopCat.ofHom (ContinuousMap.const _ ⟨(S n).point,rfl⟩)
  have he : SSet.toTop.map (constStar p) ≫ topMap h = d ≫ P.inclusion := by
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨i,t,r,hr⟩ := Linearize.Real.chart_surj T y
    change h (SSet.toTop.map (constStar p) y) = (S n).point
    rw [← hr,Linearize.Real.chart_map]
    exact (congrArg h (OrientedSphereModel.simplex_star p i r)).trans hp
  have eq : raw.map (constStar p) ≫ cmp T ≫ sing.map (topMap h) ≫ pr (S n) = 0 := by
    rw [← Category.assoc,cmp_nat,Category.assoc,← Category.assoc (sing.map _),
      ← sing.map_comp,he,sing.map_comp,Category.assoc]
    have h0 : sing.map P.inclusion ≫ pr (S n) = 0 := cokernel.condition _
    rw [h0,comp_zero,comp_zero]
  have e := congrArg (fun f => HomologicalComplex.Hom.f f (k : ℤ)) eq
  rw [comp_f,hm,Category.id_comp,zero_f] at e
  exact e

/-- On each simplex, realization of the simplicial letter agrees with
the prescribed symbol map on the actual spectrum level. -/
lemma letter_square (hp : h (realization T p).point = (S n).point)
    (c : A) (f : BasedMap (S n) (K A n)) (hf : IsLetter c f) :
    raw.map (Linearize.Real.letter A p c) ≫
      (cmp _ ≫ sing.map (topMap (modelHomeo A p h hp))) ≫ pr (K A n) =
    (cmp _ ≫ sing.map (topMap h) ≫ pr (S n)) ≫ OrdinarySpec.push f := by
  have he : SSet.toTop.map (Linearize.Real.letter A p c) ≫ topMap (modelHomeo A p h hp) =
      topMap h ≫ TopCat.ofHom f.hom := by
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨i,t,r,hr⟩ := Linearize.Real.chart_surj T y
    change modelHomeo A p h hp (SSet.toTop.map (Linearize.Real.letter A p c) y) = f (h y)
    rw [← hr,Linearize.Real.chart_map,hf]
    change LinearizeSpec.push A (realization T p).point (S n).point h
      (Linearize.comparison A p (atSimplex (Linearize.simplicialSums A p) i
        (symbol A (star p i) t c) r)) = _
    rw [Linearize.comparison_apply]
    change LinearizeSpec.push A _ _ h
      (LinearizeSpec.push A (star p i) (realization T p).point (fun x => atSimplex T i x r)
        (symbol A _ t c)) = _
    exact (congrArg (LinearizeSpec.push A (realization T p).point (S n).point h)
      (Linearize.push_symbol A (star p i) (realization T p).point (fun x => atSimplex T i x r)
        (OrientedSphereModel.simplex_star p i r) t c)).trans
      (Linearize.push_symbol A _ _ h hp _ c)
  simp only [Category.assoc]
  rw [← Category.assoc,cmp_nat,Category.assoc,← Category.assoc (sing.map _),
    ← sing.map_comp,he,sing.map_comp,Category.assoc]
  unfold pr OrdinarySpec.push
  rw [projection_map]

open private generator from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereMoore

lemma positive (k : ℕ) (x : H (K A (k+1)) C (k+1))
    (hx : ∀ c f, IsLetter c f → pullH f C (k+1) x = 0) : x = 0 := by
  obtain ⟨U,q,t,ht,_,hl,hm,_,e,he,_⟩ :=
    OrientedSphereModel.model sphereHomeo.{u} (fun j => (sphereStep j).point_eq)
      orientedCube (fun _ => rfl) (fun _ _ => rfl)
      k (Linearize.Simplex.chart (k+1)) Linearize.Simplex.chart_boundary
  let V := Linearize.Real.A A q
  let j : SSet.toTop.obj V ≅ (K A (k+1)).space := TopCat.isoOfHomeo (modelHomeo A q e he)
  refine detect_raw A (U := U) (V := V) k (by simp)
    (cmp U ≫ sing.map (topMap e) ≫ pr (S (k+1))) (sphere_low q e he k (hl k (by omega)))
    (cmp V ≫ sing.map j.hom) ?_ ?_ x hx
  · have := cmp_iso V C
    unfold pre at *
    rw [op_comp,Functor.map_comp]
    infer_instance
  · intro v
    obtain ⟨c,hc⟩ := (generator (B := A) ht hm).surjective v
    obtain ⟨f,hf⟩ := exists_letter A (k+1) c
    exact ⟨Linearize.Real.letter A q c,t,c,f,hf,hc,letter_square A q e he c f hf⟩

/-- Every singular zero-simplex is hit by a letter at the nonbasepoint of S⁰. -/
lemma zero_level (x : H (K A 0) C 0)
    (hx : ∀ c f, IsLetter c f → pullH f C 0 x = 0) : x = 0 := by
  let U := TopCat.toSSet.obj (S.{u} 0).space
  let V := TopCat.toSSet.obj (K A 0).space
  refine detect_raw A (U := U) (V := V) (-1) (by simp)
    (pr (S 0)) ?_ (𝟙 (sing.obj (K A 0).space)) ?_ ?_ x hx
  · exact (isZero_extend_X (Ordinary.R.obj U) (degreeEmbedding 0) (-1)
      (by intro k; change (0 : ℤ) + k ≠ -1; omega)).eq_of_src _ _
  · unfold pre
    change QuasiIso ((contra C).map (𝟙 (sing.obj (K A 0).space)).op)
    rw [op_id,CategoryTheory.Functor.map_id]
    infer_instance
  · intro v
    let z : S.{u} 0 := ULift.up (OrthogonalSpec.unit 0)
    let t := (simplexEquiv (S 0).space 0).symm (ContinuousMap.const _ z)
    obtain ⟨c,hc⟩ := (Linearize.levelZero A).2.surjective
      (simplexEquiv (K A 0).space 0 v (Convexity.StdSimplex.single 0))
    obtain ⟨f,hf⟩ := exists_letter A 0 c
    refine ⟨TopCat.toSSet.map (SmashSpec.pointed f).map,t,c,f,hf,?_,?_⟩
    · apply (simplexEquiv (K A 0).space 0).injective
      rw [P202.SingularChains.simplexEquiv_postcomp]
      unfold t
      rw [Equiv.apply_symm_apply]
      apply ContinuousMap.ext
      intro r
      exact (hf z).trans (hc.trans
        (congrArg (simplexEquiv (K A 0).space 0 v) (Subsingleton.elim _ _)))
    · erw [Category.id_comp]
      exact (projection_map sing (SmashSpec.pointed f)).symm

theorem detect : EMLettersSpec.detect.{u} := by
  intro B D _ _ m x y hxy
  apply sub_eq_zero.mp
  have hz : ∀ c f, IsLetter c f → pullH f D m (x-y) = 0 := by
    intro c f hf
    rw [map_sub,hxy c f hf,sub_self]
  cases m with
  | zero => exact zero_level B _ hz
  | succ k => exact positive B k _ hz

end IndexGeometry.TOP05.EMLetters
