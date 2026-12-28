import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SWhiteheadMoves
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIntegerMoves
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_7
import Mathlib.Data.List.NodupEquivFin

noncomputable section
namespace JointTopology.TwoTerm
open CategoryTheory Set HandleData SurgeryData DiskCopies LayerData
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec Homotopy.HCover.Spec
open P202Specs.Topology P202Specs.ChainLES P202Specs.LocalOrientation
open P202Specs.SpheresDisks P202Specs.RelativeSingularChains DiskSpec
open Surgery.Whitehead KTheoryFoundations
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

variable {G : Type} [Group G] {n : ℕ}

private lemma diagonal (u : Fin n → ℤˣ × G) (s : Finset (Fin n)) :
    ∃ P : FiniteGL ℤ[G] n, matrixClass P = 1 ∧
      P.val = Matrix.diagonal (fun i => if i ∈ s then
        MonoidAlgebra.single (u i).2 (u i).1.val else 1) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp [matrixClass],by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P,hP,h⟩ := ih
    refine ⟨P * WhiteheadGroup.signedBasisChange G i (u i),
      by rw [matrixClass_mul,hP,matrixClass_signed,one_mul],?_⟩
    rw [Units.val_mul,h,WhiteheadGroup.signedBasisChange_val,Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases e : j = i
    · subst j; simp [hi]
    · simp [e]

private lemma monomial (u : Fin n → ℤˣ × G) (π : Equiv.Perm (Fin n)) :
    ∃ P : FiniteGL ℤ[G] n, matrixClass P = 1 ∧
      ∀ i j, P.val i j = if π i = j then MonoidAlgebra.single (u i).2 (u i).1.val else 0 := by
  obtain ⟨D,hD,h⟩ := diagonal u Finset.univ
  refine ⟨D * permutation G π⁻¹,by rw [matrixClass_mul,hD,matrixClass_permutation,one_mul],?_⟩
  intro i j
  rw [Units.val_mul,h,Matrix.diagonal_mul]
  change _ * ((π⁻¹)⁻¹).permMatrix ℤ[G] i j = _
  simp [Equiv.Perm.permMatrix, eq_comm]

section Geometry
variable {B E I : Type} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} {V A : Set B} {k : ℕ}
    [Module ℤ[↥(deckGroup p)] (H (liftedPair p V A) k)]

/-- Uniqueness of lifting on a connected disk determines one deck element.
The two integral generators differ by a unit of the integers. -/
private lemma translated (hp : regularCover p)
    (hm : ∀ (r : ℤ[↥(deckGroup p)]) (x : H (liftedPair p V A) k),
      r • x = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom r x)
    (c d : diskPair k ⟶ liftedPair p V A) (he : ∀ x, p (c.map x).val = p (d.map x).val)
    (z w : H (diskPair k) k) (hz : IsGenerator ℤ z) (hw : IsGenerator ℤ w) :
    ∀ v : H (liftedPair p V A) k, v = pushH k c z →
    ∃ u : ℤˣ × ↥(deckGroup p), pushH k d w =
      MonoidAlgebra.single u.2 u.1.val • v := by
  intro v hv
  let x : (diskPair k).space := ⟨0,by simp⟩
  let : ContractibleSpace (diskPair k).space := Singular.diskContractible _
  obtain ⟨g,hg⟩ := hp.2 _ _ (he x)
  have hd : c ≫ (pairAction p V A g).asHom = d := by
    have eq : (fun y => g.val (c.map y).val) = fun y => (d.map y).val :=
      (P202.Topology.covering_to_library hp.1).eq_of_comp_eq
        (g.val.continuous.comp (continuous_subtype_val.comp c.map.hom.continuous))
        (continuous_subtype_val.comp d.map.hom.continuous)
        (funext fun y => (g.property _).trans (he y)) x hg
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro y
    exact Subtype.ext (congrFun eq y)
  have deck : MonoidAlgebra.single g (1 : ℤ) • v = pushH k d z := by
    rw [hm,hv,Representation.asAlgebraHom_single_one,← hd]
    unfold pushH
    rw [CategoryTheory.Functor.map_comp]
    rfl
  obtain ⟨r,hr⟩ := (Incidence.zgen hz).2 w
  obtain ⟨t,ht⟩ := (Incidence.zgen hw).2 z
  change r • z = w at hr
  change t • w = z at ht
  have tr : t*r = 1 := (Incidence.zgen hz).1 (by
    change (t*r) • z = (1 : ℤ) • z
    rw [mul_smul,hr,ht,one_smul])
  let s : ℤˣ := ⟨r,t,(mul_comm _ _).trans tr,tr⟩
  refine ⟨(s,g),?_⟩
  change s.val • z = w at hr
  change _ = MonoidAlgebra.single g s.val • _
  rw [← hr,map_zsmul]
  rcases Int.units_eq_one_or s with e | e <;> simp [e,MonoidAlgebra.single_neg,deck]

private lemma transition (hp : regularCover p)
    (hm : ∀ (r : ℤ[↥(deckGroup p)]) (x : H (liftedPair p V A) k),
      r • x = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom r x)
    (e : deckGroup p ≃* G) {core : I → (diskPair k).space → B}
    {a b : Module.Basis (Fin n) ℤ[↥(deckGroup p)] (H (liftedPair p V A) k)}
    (ha : coreBasis p V A k core a) (hb : coreBasis p V A k core b) :
    ∃ P : FiniteGL ℤ[G] n, matrixClass P = 1 ∧
      P.val = Matrix.of fun i j => MonoidAlgebra.mapDomainRingEquiv ℤ e (a.repr (b i) j) := by
  obtain ⟨α,hα⟩ := ha
  obtain ⟨β,hβ⟩ := hb
  let π := β.trans α.symm
  have h (i : Fin n) : ∃ u : ℤˣ × ↥(deckGroup p),
      b i = MonoidAlgebra.single u.2 u.1.val • a (π i) := by
    obtain ⟨c,z,hc,hz,ha⟩ := hα (π i)
    obtain ⟨d,w,hd,hw,hb⟩ := hβ i
    rw [hb]
    exact translated hp hm c d (by intro x; rw [hc,hd]; simp [π]) z w hz hw _ ha
  choose u hu using h
  obtain ⟨P,hP,h⟩ := monomial (fun i => ((u i).1,e (u i).2)) π
  refine ⟨P,hP,Matrix.ext fun i j => ?_⟩
  rw [h,Matrix.of_apply,hu,map_smul,Finsupp.smul_apply,smul_eq_mul,a.repr_self_apply]
  split <;> simp [MonoidAlgebra.mapDomainRingEquiv_single]

end Geometry

/-- Expand the same boundary in the original lower basis along either path. -/
private lemma compareRows {R M N : Type} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (σ : R ≃+* ℤ[G]) (f : M ≃ₗ[R] N)
    (a a' : Module.Basis (Fin n) R M) (c c' : Module.Basis (Fin n) R N)
    (X Y P Q : FiniteGL ℤ[G] n)
    (hx : X.val = Matrix.of fun i j => σ (c.repr (f (a i)) j))
    (hy : Y.val = Matrix.of fun i j => σ (c'.repr (f (a' i)) j))
    (hp : P.val = Matrix.of fun i j => σ (a.repr (a' i) j))
    (hq : Q.val = Matrix.of fun i j => σ (c.repr (c' i) j)) :
    P * X = Y * Q := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,hx,hy,hp,hq]
  apply Matrix.ext
  intro i j
  have hl := congrFun (Surgery.SDeckHomology.rowCoordinates a c f.toLinearMap (a' i)) j
  have hr := congrFun (Surgery.SDeckHomology.rowCoordinates c' c (LinearMap.id (R := R))
    (f (a' i))) j
  change c.repr (f (a' i)) j = ∑ s, a.repr (a' i) s * c.repr (f (a s)) j at hl
  change c.repr (f (a' i)) j = ∑ s, c'.repr (f (a' i)) s * c.repr (c' s) j at hr
  simp only [Matrix.mul_apply,Matrix.of_apply,← map_mul,← map_sum,← hl,← hr]

/-- The quantified choices are inhabited, even for an empty layer. -/
private lemma existsBasis {B E : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace E]
    [ConnectedSpace E] {p : E → B} (hp : regularCover p)
    {d k q : ℕ} {L M : Closed.{0} d} {W Y : Body (d+1)}
    {F : Face W L} {G : Face Y M} (P : HandleLayer F G k q)
    (hc : CompactSpace W.X) {j : Y.X → B} (hj : Topology.IsEmbedding j)
    {n : ℕ} (size : n = P.marks.length) :
    let A := j '' range P.old
    let V := range j
    let Q := H (liftedPair p V A) k
    let R := MonoidAlgebra ℤ (deckGroup p)
    ∀ m : Module R Q, letI := m
      (∀ (r : R) (x : Q), r • x = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom r x) →
      ∃ a : Module.Basis (Fin n) R Q, coreBasis p V A k
        (fun (i : {i // i ∈ blocks P}) x => j (i.val.2 (axis k q (OneLayer.coord k x)))) a := by
  classical
  have nd : (blocks P).Nodup := by
    have pairwise := (LayerRetract.layerMotion P (.inl hc)).1.2.2
    refine pairwise.imp ?_
    rintro a _ disj rfl
    have center : (a.2 (axis k q ⟨0,by simp⟩)) ∈ range a.2 := mem_range_self _
    exact disjoint_left.mp disj center center
  let e := (List.Nodup.getEquiv _ nd).symm.trans (finCongr
    (show (blocks P).length = n by simp [blocks,size]))
  obtain ⟨_,⟨l,hl⟩,bases⟩ := OneLayer.diskCell hp P (.inl hc) hj
  obtain ⟨o,⟨_,ho⟩,_⟩ := DLinearSign.generators ℤ k (DiskSpec.E k)
    (ContinuousLinearEquiv.refl ℝ _) 1
  obtain ⟨z,c,hz,hcmap,m,hm,b,hb,_⟩ := (bases l hl).2 (fun _ => o) (fun _ => ho)
  intro A V Q R m' hm'
  have eq : m' = m := Module.ext' _ _ (fun r x => (hm' r x).trans (hm r x).symm)
  subst m'
  refine ⟨b.reindex e,e.symm,fun i => ⟨c (e.symm i),z (e.symm i),?_,(hz (e.symm i)).1,?_⟩⟩
  · intro x
    rw [hcmap]
    exact congrFun (hl _).2 _
  · rw [Module.Basis.reindex_apply,hb]

theorem fixedPresentation : torsion := by
  intro d k L M C T hC hc b
  obtain ⟨⟨hl,hs⟩,hpath,_⟩ := HAcyclic.liftEnds C hC hc
  have hp := (Surgery.SDeckAction.universalDeck hs b).1
  obtain ⟨_,size,e,h,mu,ml,he,hu,hlow,f,hf,inv⟩ := HAcyclic.invertible T hC hc b
  refine ⟨e,h,mu,ml,he,hu,hlow,?_⟩
  let := mu
  let := ml
  let σ := MonoidAlgebra.mapDomainRingEquiv ℤ e.symm
  rw [← size] at inv
  intro choices rows
  constructor
  · let : SimplyConnectedSpace (Total b) :=
      (Homotopy.HCover.universalCover.{0,0} C.W.X hs b).2.1
    let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
    have emb := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
    obtain ⟨c,hc'⟩ := existsBasis hp T.lower T.initial.compact emb size ml hlow
    have up := existsBasis hp T.upper T.intermediate.compact (j := id) Topology.IsEmbedding.id rfl
    dsimp only at up
    rw [Set.image_id] at up
    obtain ⟨a,ha⟩ := up mu hu
    exact ⟨a,c,ha,hc'⟩
  intro a c hac
  obtain ⟨B,hB,hB'⟩ := inv.2.2 a c
  let X : FiniteGL (MonoidAlgebra ℤ (Pi1 C.W.X b)) T.upper.marks.length :=
    ⟨_,B,hB,hB'⟩
  refine ⟨X,?_,fun Y hy => matrixClass_reduction hy,
    matrixClass_eq_one_of_reducesToIdentity,?_⟩
  · apply Matrix.ext
    intro r s
    change σ (c.repr (f (a r)) s) = _
    rw [hf]
    rfl
  intro a' c' hac'
  obtain ⟨B',hY,hY'⟩ := inv.2.2 a' c'
  let Y : FiniteGL (MonoidAlgebra ℤ (Pi1 C.W.X b)) T.upper.marks.length :=
    ⟨_,B',hY,hY'⟩
  obtain ⟨P,hP,pval⟩ := transition hp hu e.symm hac.1 hac'.1
  obtain ⟨Q,hQ,qval⟩ := transition hp hlow e.symm hac.2 hac'.2
  have eq := compareRows σ f a a' c c' X Y P Q rfl rfl pval qval
  refine ⟨Y,P,Q,?_,pval,qval,hP,hQ,eq,?_⟩
  · apply Matrix.ext
    intro r s
    change σ (c'.repr (f (a' r)) s) = _
    rw [hf]
    rfl
  · have ht := congrArg matrixClass eq
    rwa [matrixClass_mul,matrixClass_mul,hP,hQ,one_mul,mul_one] at ht

theorem twoTermTorsion : statement :=
  ⟨fixedPresentation, @matrixClass_move, @matrixClass_reduction,
    @matrixClass_eq_one_of_reducesToIdentity, @integerReduction, @trivialGroupReduction⟩

end JointTopology.TwoTerm
