import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomologyLineSign
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomologyFrameBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomologyUnitFiber
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomologySuspension
import Mathlib.RingTheory.Polynomial.Vieta
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Chern
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ExcisionMayerVietoris
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Comparison.DeRhamRing
import Mathlib.RingTheory.Noetherian.Orzech
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RankOne
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsSmashComparison
import Mathlib.Data.Finsupp.Multiset
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexProjective
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory JointTopology.Bundles P202Specs.CupProduct P202Specs.SingularChains
open scoped DirectSum
namespace IndexGeometry.TOP05.ThomHomology
open ThomHomologySpec ComplexProjectiveSpec
open private homStable limitEval from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexProjective
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

lemma dualGenerator {M : Type} [AddCommGroup M] [Module ℤ M] (e : M ≃ₗ[ℤ] ℤ)
    (f : M →ₗ[ℤ] ℤ) (h : Function.Surjective (fun z : ℤ => z • f)) :
    ∃! y : M, f y = 1 := by
  obtain ⟨z,hz⟩ := h e.toLinearMap
  have eq (a : M) : z * f a = e a := DFunLike.congr_fun hz a
  refine ⟨z • e.symm 1, ?_, ?_⟩
  · change f (z • e.symm 1) = 1
    rw [map_zsmul, smul_eq_mul, eq, e.apply_symm_apply]
  · intro y hy
    apply e.injective
    rw [map_zsmul, e.apply_symm_apply, ← eq y, hy, smul_eq_mul]

lemma projectiveHomology (S : Grass.Schubert.Model ℂ 1) (i : ℕ) :
    Nonempty (HZ limitSpace (2*i) ≃ₗ[ℤ] ℤ) := by
  let F := homologyFunctor ℤ ℤ ((2*i : ℕ) : ℤ)
  have := homStable S i (2*i) le_rfl
  let e := (F.mapIso (JointTopology.ProjectiveRing.quotientIso i)).toLinearEquiv.trans
    (asIso (F.map (TopCat.ofHom (stage i)))).toLinearEquiv
  obtain ⟨a⟩ := (P202.ComplexProjective.homology i (2*i)).1 ⟨i,le_rfl,rfl⟩
  exact ⟨e.symm.trans a⟩

theorem projective : ThomHomologySpec.projective := by
  obtain ⟨_,⟨S⟩,_,a,_,_,_,pos,_,_,powers⟩ := ComplexProjective.calculation
  refine ⟨-a,pos,?_⟩
  intro μ i
  let := (μ.ring limitSpace).gradedRing
  obtain ⟨u,hu,he⟩ := ((powers μ).2 (i+1)).2
  obtain ⟨e⟩ := projectiveHomology S (i+1)
  let ev : H ℤ limitSpace (2*(i+1)) →ₗ[ℤ] (HZ limitSpace (2*(i+1)) →ₗ[ℤ] ℤ) := P202Specs.UniversalCoefficientsCohomology.evaluation ℤ ℤ
    (ordinaryComplex ℤ ℤ limitSpace) (2*(i+1) : ℕ)
  have hs : Function.Surjective (fun z : ℤ => z • ev u) := by
    intro f
    obtain ⟨v,rfl⟩ := (limitEval S (2*(i+1))).2 f
    obtain ⟨z,rfl⟩ := hu.2 v
    exact ⟨z,(map_zsmul ev z u).symm⟩
  obtain ⟨y,hy,unique⟩ := dualGenerator (M := HZ limitSpace (2*(i+1))) e (ev u) hs
  refine ⟨y,⟨u,he,hy⟩,?_⟩
  rintro w ⟨v,hv,hw⟩
  have eq : u = v := DirectSum.of_injective _ (he.symm.trans hv)
  exact unique w (eq.symm ▸ hw)

lemma length_le (m : Exp) : ThomHomologySpec.length m ≤ weight m := by
  unfold ThomHomologySpec.length weight Finsupp.sum
  exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos i)

def forgetLength {r k : ℕ} (h : k ≤ r) : Mono r k ≃ Word k where
  toFun m := ⟨m.val,m.property.1⟩
  invFun m := ⟨m.val,m.property,(length_le _).trans (m.property.le.trans h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem stable : ThomHomologySpec.stable := by
  intro A R b hb
  refine ⟨fun r k hr hk => ((b r k hr).reindex (forgetLength hk)).repr.symm, ?_, ?_⟩
  · intro r k hr hk m
    refine ⟨(forgetLength hk).symm m,rfl,?_⟩
    rw [Module.Basis.repr_symm_single_one,Module.Basis.reindex_apply]
  · intro r s k l hr hs hk hl m n
    obtain ⟨t,ht,prod⟩ := hb r s k l hr hs ((forgetLength hk).symm m)
      ((forgetLength hl).symm n)
    refine ⟨forgetLength (Nat.add_le_add hk hl) t,ht,?_⟩
    simp only [Module.Basis.repr_symm_single_one, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply]
    exact prod

open P202.Cellular P202Specs.CellularChains P202Specs.CellularComparison
open P202.Homology.CellularComparison

section Cellular
variable (X : Type) [TopologicalSpace X] [CWStructure X]

lemma emptyGroup (n : ℕ) (h : IsEmpty (Cell X n)) :
    Limits.IsZero (chainGroup X ℤ ℤ n) := by
  obtain ⟨e⟩ := P202.Homology.cellularCellGroups X ℤ ℤ n
  exact ModuleCat.isZero_iff_subsingleton.mpr (e.injective.subsingleton)

lemma emptyHomology (n : ℕ) (h : IsEmpty (Cell X n)) :
    Subsingleton (HZ (TopCat.of X) n) := by
  have := ModuleCat.subsingleton_of_isZero (emptyGroup X n h)
  have h1 : Subsingleton (HZ (skeletalSpace X (n+1)) n) := ((ModuleCat.mono_iff_injective (skeletalProjection X ℤ ℤ n)).mp
    inferInstance).subsingleton
  have h2 : Subsingleton (HZ (skeletalSpace X (n+2)) n) := ((ModuleCat.epi_iff_surjective (skeletalAdvance X ℤ ℤ n)).mp
    inferInstance).subsingleton
  have := skeletalStabilization X ℤ ℤ n (n+2) le_rfl
  exact ((ModuleCat.epi_iff_surjective
    ((homologyFunctor ℤ ℤ (n : ℤ)).map (skeletonToSpace X (n+2)))).mp
    inferInstance).subsingleton

lemma projectIso (n : ℕ) (h : IsEmpty (Cell X n)) :
    IsIso (skeletalProjection X ℤ ℤ (n+1)) := by
  have hz : (cellularWindow X ℤ ℤ (n+1)).g = 0 := by
    change (cellularComplex X ℤ ℤ).d (n+1) ((ComplexShape.down ℕ).next (n+1)) = 0
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n+1) n by simp)]
    exact (emptyGroup X n h).eq_zero_of_tgt _
  have : Epi (skeletalProjection X ℤ ℤ (n+1)) :=
    (projection_window_exact X ℤ ℤ (n+1)).epi_f hz
  exact isIso_of_mono_of_epi _

lemma includeIso (n : ℕ) (h : IsEmpty (Cell X (n+1))) :
    IsIso ((homologyFunctor ℤ ℤ (n : ℤ)).map (skeletonToSpace X (n+1))) := by
  have : CategoryTheory.Mono (skeletalAdvance X ℤ ℤ n) :=
    (skeletalBoundary_advance_exact X ℤ ℤ n).mono_g ((emptyGroup X (n+1) h).eq_zero_of_src _)
  have := isIso_of_mono_of_epi (skeletalAdvance X ℤ ℤ n)
  have := skeletalStabilization X ℤ ℤ n (n+2) le_rfl
  have eq : skeletonToSpace X (n+1) =
      skeletonInclusion X (Nat.le_succ (n+1)) ≫ skeletonToSpace X (n+2) := rfl
  rw [eq, Functor.map_comp]
  change IsIso (skeletalAdvance X ℤ ℤ n ≫ (homologyFunctor ℤ ℤ (n : ℤ)).map (skeletonToSpace X (n+2)))
  infer_instance

end Cellular

open ThomLevels
theorem topLayers (A : Utower) (r : ℕ) (hr : 0 < r) (b : Tables A)
    (w : CWStructure (A.level r))
    (even : let := w; ∀ i, IsEmpty (Cell (A.level r) (2*i+1))) :
    layers A r hr b := by
  let := w
  refine ⟨w,even,?_⟩
  intro k
  let n := deg r k
  let X := ↥(A.level r)
  have hi := includeIso X n (even (r+k))
  have hp : IsIso (skeletalProjection X ℤ ℤ n) := by
    have hn : n = 2*(r+k-1)+1+1 := by unfold n deg; omega
    rw [hn]
    exact projectIso X _ (even _)
  let i := (asIso ((homologyFunctor ℤ ℤ (n : ℤ)).map
    (skeletonToSpace X (n+1)))).toLinearEquiv
  let p := (asIso (skeletalProjection X ℤ ℤ n)).toLinearEquiv
  refine ⟨fun a => i.symm (b r k hr a), fun a => i.apply_symm_apply _,
    (b r k hr).repr.symm.trans (i.symm.trans p), ?_⟩
  intro a
  rw [LinearEquiv.trans_apply, Module.Basis.repr_symm_single_one]
  rfl


open ThomLevels.CellAssembly JointTopology JointTopology.Bundles.Grass Set
open scoped OnePoint

/-- Keep track of cell dimensions while passing from the compatible
finite atlases to the given final topology on the union. -/
lemma unionDimensions {V : ℕ → Type} [∀ n, TopologicalSpace (V n)] [∀ n, T2Space (V n)]
    {J : Type} (l : ∀ n, V n → J) (δ : J → ℕ)
    (finite : ∀ n, (range (l n)).Finite) (atlas : ∀ n, Atlas δ (l n))
    (i : ∀ n, Inclusion (l n) (l (n+1))) (U : GrassSpec.Union V)
    (comm : ∀ n x, U.inc (n+1) ((i n).f x) = U.inc n x) :
    ∃ w : CWStructure U.space, letI := w
      ∀ m, ∃ tag : Cell U.space m → J, Function.Injective tag ∧ ∀ c, δ (tag c) = m := by
  classical
  let a : ∀ n, Atlas δ (l n) :=
    Nat.rec (atlas 0) fun n old => extendAtlas (i n) old (atlas (n+1))
  choose W charts using fun n => realize (a n) (finite n)
  let := W
  have sub (n) : HCWGlueSpec.SubcomplexMap (i n).f := by
    apply Grassmann.Tower.byCells _ (i n).inj
    intro m c
    obtain ⟨⟨j,hj,rfl⟩,hc⟩ := (charts n).1 m c
    have next : j ∈ range (l (n+1)) := by
      obtain ⟨x,hx⟩ := hj
      exact ⟨_,((i n).lab x).trans hx⟩
    obtain ⟨d,hd⟩ := (charts (n+1)).2 j next
    refine ⟨d,?_⟩
    rw [hd,hc]
    change (extendAtlas (i n) (a n) (atlas (n+1)) j next).f = _
    rw [extendAtlas,dite_eq_left hj]
    rfl
  let f (n) : C(V n,U.space) := ⟨U.inc n,(U.emb n).continuous⟩
  obtain ⟨w,_,rep⟩ := HCWGlue.unionCW V (fun n => (i n).f) sub U.space f
    (fun n => (U.emb n).injective) (fun n => ContinuousMap.ext (comm n))
    U.cover U.finalTopology
  refine ⟨w,?_⟩
  intro m
  have present (c : Cell U.space m) :
      ∃ j n, δ j = m ∧ j ∈ range (l n) ∧
        ∀ x : V n, l n x = j → U.inc n x ∈ openCell U.space m c := by
    obtain ⟨n,d,hd⟩ := rep m c
    obtain ⟨t,ht⟩ := (charts n).1 m d
    refine ⟨t.val,n,t.property.2,t.property.1,?_⟩
    intro x hx
    obtain ⟨z,hz⟩ := ((entry (a n) m t).image x).mpr hx
    unfold openCell interiorMap
    rw [hd,ht]
    exact ⟨z,congrArg (U.inc n) hz⟩
  choose tag stage ht using present
  refine ⟨tag,?_,fun c => (ht c).1⟩
  have lift (c : Cell U.space m) (n : ℕ) (h : stage c ≤ n) :
      tag c ∈ range (l n) ∧
      ∀ x : V n, l n x = tag c → U.inc n x ∈ openCell U.space m c := by
    induction n,h using Nat.le_induction with
    | base => exact (ht c).2
    | succ n _ ih =>
      obtain ⟨⟨x,hx⟩,ih⟩ := ih
      refine ⟨⟨_,((i n).lab x).trans hx⟩,?_⟩
      intro y hy
      obtain ⟨z,rfl⟩ := (i n).sat y ⟨x,hx.trans hy.symm⟩
      rw [comm]
      exact ih z (((i n).lab z).symm.trans hy)
  intro c d e
  obtain ⟨⟨x,hx⟩,hc⟩ := lift c _ (le_max_left _ (stage d))
  have hd := (lift d _ (le_max_right (stage c) _)).2 x (hx.trans e)
  have eq : (⟨m,c⟩ : Idx U.space) = ⟨m,d⟩ :=
    ((idx_iff _ _).mpr (hc x hx)).symm.trans ((idx_iff _ _).mpr hd)
  exact eq_of_heq (Sigma.mk.inj eq).2

theorem schubertAtlas (A : Utower) (r : ℕ) :
    let M := Grassmann.Tower.models ℂ r
    letI := M.cw
    ∃ w : CWStructure (A.level r), letI := w
      ∀ m, ∃ tag : Cell (A.level r) m → Option (Idx (Plane ℂ r ⊤)),
        Function.Injective tag ∧ ∀ c, BaseStage.deg (Plane ℂ r ⊤) ℂ r (tag c) = m := by
  let M := Grassmann.Tower.models ℂ r
  let := M.cw
  let := complexTotalHaus r
  have stage (n : ℕ) : ∃ D : BaseStage (Plane ℂ r ⊤) (Models.standard ℂ r n),
      D.j = extendPlane le_top := by
    obtain ⟨S,hS,_,he,_⟩ := M.stages n
    exact ⟨⟨Charts.span_surjective,extendPlane le_top,he,S,hS,
      fun _ b => Schubert.disk_frame b⟩,rfl⟩
  choose D hD using stage
  choose i hi he using fun n => (D n).transition (D (n+1)) (by
    intro a
    rw [hD,hD]
    rfl)
  have comm (n) (x : OnePoint (Utotal r n)) :
      (A.U r).inc (n+1) ((i n).f x) = (A.U r).inc n x := by
    induction x using OnePoint.rec with
    | infty => rw [hi,A.basedInc,A.basedInc]
    | coe z =>
      obtain ⟨⟨a,v⟩,rfl⟩ := evaluationSurj (Models.standard ℂ r n) (D n).sur z
      rw [he]
      exact (congrArg ((A.U r).inc (n+1)) (A.step r n a v).symm).trans
        ((A.U r).compat n _)
  exact unionDimensions (fun n => (D n).label)
    (BaseStage.deg (Plane ℂ r ⊤) ℂ r) (fun n => (D n).finite)
    (fun n => (D n).atlas) i (A.U r) comm

theorem schubertDimensions (A : Utower) (r : ℕ) :
    ∃ w : CWStructure (A.level r), letI := w
      ∀ m, Cell (A.level r) m → m = 0 ∨ ∃ k, m = 2*(r+k) := by
  let M := Grassmann.Tower.models ℂ r
  let := M.cw
  obtain ⟨w,hw⟩ := schubertAtlas A r
  refine ⟨w,?_⟩
  intro m c
  obtain ⟨tag,_,h⟩ := hw m
  have eq := h c
  cases he : tag c with
  | none => rw [he] at eq; exact Or.inl eq.symm
  | some v =>
    obtain ⟨j,d⟩ := v
    rw [he] at eq
    rw [← eq]
    right
    have h := M.dimension j d
    rw [Schubert.dim,Complex.finrank_real_complex] at h
    refine ⟨∑ t, (M.label ⟨j,d⟩ t - t.val),?_⟩
    rw [BaseStage.deg,fiberDim,Complex.finrank_real_complex]
    dsimp
    omega

theorem cellConsequences (A : Utower) (r : ℕ) (hr : 0 < r) (b : Tables A) :
    (∀ i, Subsingleton (HZ (T A r) (2*i+1))) ∧
    (∀ i, 0 < i → i < r → Subsingleton (HZ (T A r) (2*i))) ∧
    ∀ h, layers A r h b := by
  obtain ⟨w,hw⟩ := schubertDimensions A r
  let := w
  have odd (i) : IsEmpty (Cell (A.level r) (2*i+1)) := by
    constructor
    intro c
    rcases hw _ c with e | ⟨k,e⟩ <;> omega
  refine ⟨fun i => emptyHomology (A.level r) _ (odd i),?_,fun _ => topLayers A r hr b w odd⟩
  intro i hi hi'
  apply emptyHomology (A.level r)
  constructor
  intro c
  rcases hw _ c with e | ⟨k,e⟩ <;> omega


open P202Specs.CohomologyPairs

abbrev Cups := NaturalCohomologyRing.{0,0} ℤ

lemma sameProduct (μ ν : Cups) (X : TopCat.{0}) (p q : ℕ)
    (a : H ℤ X p) (b : H ℤ X q) :
    (μ.ring X).product p q a b = (ν.ring X).product p q a b := by
  have hs (n : ℕ) : Function.Surjective ((ordinaryCochains ℤ ℤ X).homologyπ (n : ℤ)) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨u,rfl⟩ := hs p a
  obtain ⟨v,rfl⟩ := hs q b
  obtain ⟨c,hc,ec⟩ := (μ.ring X).represents p q u v
  obtain ⟨d,hd,ed⟩ := (ν.ring X).represents p q u v
  rw [ec,ed,P202.CupProduct.cocycleValue_injective ℤ X _ (hc.trans hd.symm)]

def power (μ : Cups) (x : H ℤ limitSpace 2) (n : ℕ) : HStar ℤ limitSpace :=
  letI := (μ.ring limitSpace).gradedRing
  (DirectSum.of _ 2 x)^n

lemma powerStep (μ : Cups) (x : H ℤ limitSpace 2) (n p : ℕ) (a : H ℤ limitSpace p)
    (h : power μ x n = DirectSum.of _ p a) :
    power μ x (n+1) = DirectSum.of _ (p+2) ((μ.ring limitSpace).product p 2 a x) := by
  let := (μ.ring limitSpace).gradedRing
  unfold power at *
  rw [pow_succ,h,DirectSum.of_mul_of,(μ.ring limitSpace).product_eq]

lemma samePower (μ ν : Cups) (x : H ℤ limitSpace 2)
    (h : infinitePresentation μ x) (i : ℕ) : power μ x (i+1) = power ν x (i+1) := by
  induction i with
  | zero => simp [power]
  | succ i ih =>
    obtain ⟨a,_,ha⟩ := (h (i+1)).2
    rw [powerStep μ x (i+1) _ a ha,powerStep ν x (i+1) _ a (ih.symm.trans ha),
      sameProduct μ ν]

lemma uniformDual :
    ∃ x, Positive x ∧ ∀ i, ∃ y, ∀ μ, Dual μ x i y := by
  obtain ⟨x,hx,h⟩ := projective
  obtain ⟨⟨μ⟩,⟨S⟩,_⟩ := ComplexProjective.calculation
  obtain ⟨g,hg,hxg⟩ := hx
  have pres := ComplexProjective.infiniteOfFinite S μ x
    (ComplexProjective.finiteOfPositive μ x hg hxg)
  refine ⟨x,⟨g,hg,hxg⟩,?_⟩
  intro i
  obtain ⟨y,⟨a,ha,hy⟩,_⟩ := h μ i
  exact ⟨y,fun ν => ⟨a,(samePower μ ν x pres i).symm.trans ha,hy⟩⟩


def oneWord : ∀ i, ThomHomologySpec.Mono 1 i
  | 0 => ⟨0,by simp [weight,ThomHomologySpec.length]⟩
  | j+1 => ⟨Finsupp.single j 1,by simp [weight,ThomHomologySpec.length]⟩

lemma oneWord_unique (i : ℕ) (m : ThomHomologySpec.Mono 1 i) : m = oneWord i := by
  rcases m with ⟨m,rfl,h⟩
  have bound : m.toMultiset.card ≤ 1 := by rw [Finsupp.card_toMultiset]; exact h
  apply Subtype.ext
  rcases Nat.eq_zero_or_pos m.toMultiset.card with hz | hp
  · have he := Finsupp.toMultiset_eq_iff.mp (Multiset.card_eq_zero.mp hz)
    simp at he
    subst m
    simp [weight,oneWord]
  · obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp (le_antisymm bound hp)
    have he := Finsupp.toMultiset_eq_iff.mp hj
    rw [Multiset.toFinsupp_singleton] at he
    subst m
    have hw : weight (Finsupp.single j 1) = j+1 := by simp [weight]
    exact (congrArg (fun k => (oneWord k).val) hw).symm

lemma primitiveEquiv {M : Type} [AddCommGroup M] [Module ℤ M] (e : M ≃ₗ[ℤ] ℤ)
    (f : M →ₗ[ℤ] ℤ) (y : M) (hy : f y = 1) :
    ∃ g : ℤ ≃ₗ[ℤ] M, g 1 = y := by
  have eq (a : M) : f a = e a * f (e.symm 1) := by
    rw [← smul_eq_mul, ← map_zsmul]
    congr 1
    apply e.injective
    rw [map_zsmul,e.apply_symm_apply,smul_eq_mul,mul_one]
  have hn : f (e.symm 1) ≠ 0 := by
    intro h
    rw [eq y,h,mul_zero] at hy
    contradiction
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      rw [eq a,eq b] at h
      exact e.injective (mul_right_cancel₀ hn h)
    · intro a
      exact ⟨a • y, by rw [map_zsmul,hy,smul_eq_mul,mul_one]⟩
  exact ⟨(LinearEquiv.ofBijective f bij).symm,
    (LinearEquiv.symm_apply_eq _).mpr hy.symm⟩

theorem rankOneBasis (A : Utower) (R : ThomRingSpec.Ring A)
    (c : RankOneSpec.Coordinate A R) (i : ℕ)
    {x : H ℤ limitSpace 2} {y : HZ limitSpace (2*(i+1))}
    (hy : ∀ μ, Dual μ x i y) :
    ∃ b : Module.Basis (ThomHomologySpec.Mono 1 i) ℤ (B A 1 i),
      HEq (((homologyFunctor ℤ ℤ (2*(i+1) : ℕ)).map
        (TopCat.ofHom (⟨c.h,c.h.continuous⟩ : C(RankOneSpec.P,A.level 1)))) y)
        (b (oneWord i)) := by
  obtain ⟨⟨μ⟩,⟨S⟩,_⟩ := ComplexProjective.calculation
  obtain ⟨a,_,ha⟩ := hy μ
  obtain ⟨e⟩ := projectiveHomology S (i+1)
  let f : HZ limitSpace (2*(i+1)) →ₗ[ℤ] ℤ :=
    P202Specs.UniversalCoefficientsCohomology.evaluation ℤ ℤ
      (ordinaryComplex ℤ ℤ limitSpace) (2*(i+1) : ℕ) a
  obtain ⟨g,hg⟩ := primitiveEquiv e f y ha
  let : Unique (ThomHomologySpec.Mono 1 i) := ⟨⟨oneWord i⟩,oneWord_unique i⟩
  unfold B deg
  rw [Nat.add_comm 1 i]
  let E := ((homologyFunctor ℤ ℤ (2*(i+1) : ℕ)).mapIso
    (TopCat.isoOfHomeo (X := limitSpace) (Y := T A 1) c.h)).toLinearEquiv
  refine ⟨(Module.Basis.singleton _ ℤ).map (g.trans E),?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.trans_apply,hg]
  rfl


open JointGeometry.Spectra.Specs
open scoped TensorProduct
open private continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

lemma forgetIso (X Y : BasedSpace.{0}) (n : ℕ) :
    IsIso ((homologyFunctor ℤ ℤ (n : ℤ)).map (SmashSpec.forgetK X Y).map) := by
  have h : IsIso (OrdinarySpec.sing.map (SmashSpec.forgetK X Y).map) := by
    apply SmashComparison.singIso _ (fun _ _ e => e)
    intro K g
    exact ⟨⟨g,@continuous_to_kification (X × Y) instTopologicalSpaceProd K g⟩,fun _ => rfl⟩
  change IsIso ((HomologicalComplex.homologyFunctor _ _ (n : ℤ)).map
    (OrdinarySpec.sing.map (SmashSpec.forgetK X Y).map))
  infer_instance

lemma transportDegree (X : TopCat.{0}) (n m : ℕ) (e : n = m) (x : HZ X n) :
    ∃ y : HZ X m, HEq x y := by
  subst m
  exact ⟨x,HEq.rfl⟩

def blockMorphism {A : Utower} (R : ThomRingSpec.Ring A) (r s : ℕ) :
    (Spaces.product (A.level r) (A.level s)).space ⟶ T A (r+s) :=
  @TopCat.ofHom (Spaces.product (A.level r) (A.level s)).space
    (T A (r+s)) _ _ ⟨fun p => R.mul r s p.1 p.2, R.cont r s⟩

theorem product_unique (A : Utower) (R : ThomRingSpec.Ring A) (r s k l : ℕ)
    (x : B A r k) (y : B A s l) :
    ∃! z, Product A R r s k l x y z := by
  let n := deg r k + deg s l
  let F := homologyFunctor ℤ ℤ (n : ℤ)
  let j := (SmashSpec.forgetK (A.level r) (A.level s)).map
  let m := blockMorphism R r s
  have h : IsIso (F.map j) := forgetIso _ _ n
  let a := JointGeometry.Homology.Specs.homologyCross ℤ (T A r) (T A s)
    (deg r k) (deg s l) (x ⊗ₜ[ℤ] y)
  obtain ⟨u,hu⟩ := (ModuleCat.epi_iff_surjective (F.map j)).mp inferInstance a
  obtain ⟨z,hz⟩ := transportDegree (T A (r+s)) n (deg (r+s) (k+l))
    (by unfold n deg; omega) (F.map m u)
  refine ⟨z,⟨h,u,hu,hz⟩,?_⟩
  rintro w ⟨_,v,hv,hw⟩
  have eq := (ModuleCat.mono_iff_injective (F.map j)).mp inferInstance (hv.trans hu.symm)
  subst v
  exact eq_of_heq (hw.symm.trans hz)

abbrev First (A : Utower) := ∀ i, Module.Basis (ThomHomologySpec.Mono 1 i) ℤ (B A 1 i)

def Normalized (A : Utower) (R : ThomRingSpec.Ring A) (c : RankOneSpec.Coordinate A R)
    (x : H ℤ limitSpace 2) (d : First A) : Prop :=
  ∀ i, ∃ y, (∀ μ, Dual μ x i y) ∧
    HEq (((homologyFunctor ℤ ℤ (2*(i+1) : ℕ)).map
      (TopCat.ofHom (⟨c.h,c.h.continuous⟩ : C(RankOneSpec.P,A.level 1)))) y)
      (d i (oneWord i))

theorem normalizedBasis :
    ∃ x, Positive x ∧ ∀ (A : Utower) (R : ThomRingSpec.Ring A)
      (c : RankOneSpec.Coordinate A R), ∃ d, Normalized A R c x d := by
  obtain ⟨x,hx,H⟩ := uniformDual
  refine ⟨x,hx,?_⟩
  intro A R c
  choose y hy using H
  choose d hd using fun i => rankOneBasis A R c i (hy i)
  exact ⟨d,fun i => ⟨y i,hy i,hd i⟩⟩

/-- Extend the normalized first level by the
actual block products, with no changes of the basis in rank one. -/
def blockExtension : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ (c : RankOneSpec.Coordinate A R) x, Positive x →
      ∀ d, Normalized A R c x d →
        ∃ b : Tables A, (∀ i, b 1 i (by decide) = d i) ∧ blocks A R b

theorem calculation_of_extension (ext : blockExtension) : ThomHomologySpec.calculation := by
  obtain ⟨x,hx,first⟩ := normalizedBasis
  refine ⟨RankOne.stableOrientation.1,RankOne.comparison,x,hx,?_⟩
  intro A R fin bl comp swap c
  obtain ⟨d,hd⟩ := first A R c
  obtain ⟨b,hb,mul⟩ := ext A R fin bl comp swap c x hx d hd
  refine ⟨b,?_,mul,fun r hr => cellConsequences A r hr b⟩
  intro μ i
  obtain ⟨y,hy,he⟩ := hd i
  refine ⟨y,hy μ,oneWord i,?_,?_⟩
  · cases i <;> rfl
  · rw [hb]
    exact he


lemma exponent_bound (m : Exp) (i : ℕ) : (i+1)*m i ≤ weight m := by
  by_cases h : m i = 0
  · simp [h]
  exact Finset.single_le_sum (f := fun j => (j+1)*m j) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr h)

instance monoFinite (r k : ℕ) : Finite (ThomHomologySpec.Mono r k) := by
  let f : ThomHomologySpec.Mono r k → Fin k → Fin (k+1) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (Nat.succ_pos i.val)).trans
      ((exponent_bound m.val i).trans m.property.1.le))⟩
  have vanish (m : ThomHomologySpec.Mono r k) (i : ℕ) (hi : ¬ i < k) : m.val i = 0 := by
    by_contra h
    have := (Nat.le_mul_of_pos_right (i+1) (Nat.pos_of_ne_zero h)).trans
      ((exponent_bound m.val i).trans m.property.1.le)
    omega
  apply Finite.of_injective f
  intro m n e
  apply Subtype.ext
  ext i
  by_cases hi : i < k
  · exact congrArg Fin.val (congrFun e ⟨i,hi⟩)
  · rw [vanish m i hi,vanish n i hi]

/-- A Schubert upper bound and integral delta pairings suffice. No
determinant over a field or rationalization is needed. -/
lemma basis_of_pairing {ι M : Type} [Finite ι] [AddCommGroup M] [Module ℤ M]
    (v : ι → M) (bound : M →ₗ[ℤ] (ι →₀ ℤ)) (hi : Function.Injective bound)
    (pair : M →ₗ[ℤ] (ι →₀ ℤ)) (h : ∀ i, pair (v i) = Finsupp.single i 1) :
    ∃ b : Module.Basis ι ℤ M, ∀ i, b i = v i := by
  classical
  let := Fintype.ofFinite ι
  have sur : Function.Surjective pair := by
    intro a
    refine ⟨∑ i ∈ a.support, a i • v i, ?_⟩
    rw [map_sum]
    simp only [map_zsmul,h]
    ext i
    simp [Finsupp.single_apply,Finsupp.mem_support_iff]
    exact Eq.symm
  let e := LinearEquiv.ofBijective pair
    ⟨IsNoetherian.injective_of_surjective_of_injective bound pair hi sur,sur⟩
  refine ⟨Module.Basis.ofRepr e,fun i => ?_⟩
  exact e.symm_apply_eq.mpr (h i).symm


def encode : List ℕ → Exp
  | [] => 0
  | 0 :: xs => encode xs
  | (j+1) :: xs => Finsupp.single j 1 + encode xs

lemma encode_weight (xs : List ℕ) : weight (encode xs) = xs.sum := by
  induction xs with
  | nil => simp [weight,encode]
  | cons j xs ih =>
    cases j with
    | zero => simp [encode,ih]
    | succ j =>
      rw [encode,List.sum_cons,← ih]
      unfold weight
      rw [Finsupp.sum_add_index' (fun i => Nat.mul_zero _) (fun i => Nat.mul_add _)]
      simp

lemma encode_decode (xs : List ℕ) :
    ∃ z : ℕ, (xs : Multiset ℕ) =
      (encode xs).toMultiset.map Nat.succ + Multiset.replicate z 0 := by
  induction xs with
  | nil => exact ⟨0,by simp [encode]⟩
  | cons j xs ih =>
    obtain ⟨z,hz⟩ := ih
    cases j with
    | zero =>
      refine ⟨z+1,?_⟩
      rw [encode,← Multiset.cons_coe,hz,Multiset.replicate_succ,Multiset.add_cons]
    | succ j =>
      refine ⟨z,?_⟩
      rw [← Multiset.cons_coe,hz]
      simp [encode,Multiset.cons_add]

lemma encode_length (xs : List ℕ) : ThomHomologySpec.length (encode xs) ≤ xs.length := by
  obtain ⟨z,hz⟩ := encode_decode xs
  have h := congrArg Multiset.card hz
  simp only [Multiset.coe_card,Multiset.card_add,Multiset.card_map,
    Multiset.card_replicate,Finsupp.card_toMultiset] at h
  exact h.ge.trans' (Nat.le_add_right _ _)

lemma encode_injective {xs ys : List ℕ} (hx : xs.SortedLE) (hy : ys.SortedLE)
    (hl : xs.length = ys.length) (he : encode xs = encode ys) : xs = ys := by
  obtain ⟨z,hz⟩ := encode_decode xs
  obtain ⟨w,hw⟩ := encode_decode ys
  rw [he] at hz
  have a := congrArg Multiset.card hz
  have b := congrArg Multiset.card hw
  simp only [Multiset.coe_card,Multiset.card_add,Multiset.card_replicate] at a b
  have : z = w := by omega
  subst z
  exact List.Perm.eq_of_sortedLE hx hy (Multiset.coe_eq_coe.mp (hz.trans hw.symm))

open Grass.Charts (Index)
def parts {r : ℕ} (a : Index r) (j : Fin r) := a j - j.val

lemma slope {r : ℕ} (a : Index r) (i j : Fin r) (h : i ≤ j) :
    a i + j.val ≤ a j + i.val := by
  rcases j with ⟨j,hj⟩
  change i.val ≤ j at h
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have e : a ⟨j,by omega⟩ < a ⟨j+1,hj⟩ := a.strictMono (by simp)
    have := ih (by omega)
    simp only at this ⊢
    omega

lemma parts_lt {r : ℕ} (a : Index r) (i : Fin r) : i.val ≤ a i := by
  have := slope a ⟨0,Nat.zero_lt_of_lt i.isLt⟩ i (Nat.zero_le _)
  simp only [Nat.add_zero] at this
  omega

lemma sortedParts {r : ℕ} (a : Index r) : (List.ofFn (parts a)).SortedLE := by
  rw [List.sortedLE_iff_pairwise,List.pairwise_ofFn]
  intro i j h
  have := slope a i j h.le
  unfold parts
  omega

def labelWord {r : ℕ} (a : Index r) := encode (List.ofFn (parts a))

lemma labelInjective {r : ℕ} : Function.Injective (@labelWord r) := by
  intro a b h
  have e := List.ofFn_injective (encode_injective (sortedParts a) (sortedParts b)
    (by simp) h)
  ext i
  have d := congrFun e i
  unfold parts at d
  have := parts_lt a i
  have := parts_lt b i
  omega

lemma cellBound (A : Utower) (r k : ℕ) (hr : 0 < r) :
    ∃ w : CWStructure (A.level r), letI := w
      (∀ i, IsEmpty (Cell (A.level r) (2*i+1))) ∧
      Nonempty (Cell (A.level r) (deg r k) ↪ ThomHomologySpec.Mono r k) := by
  let M := Grassmann.Tower.models ℂ r
  let := M.cw
  obtain ⟨w,hw⟩ := schubertAtlas A r
  let := w
  have dim (j : Idx (Plane ℂ r ⊤)) :
      BaseStage.deg (Plane ℂ r ⊤) ℂ r (some j) = 2*((∑ t, parts (M.label j) t)+r) := by
    have h := M.dimension j.1 j.2
    rw [Schubert.dim,Complex.finrank_real_complex] at h
    rw [BaseStage.deg,fiberDim,Complex.finrank_real_complex,Nat.mul_add]
    exact congrArg (· + 2*r) h.symm
  refine ⟨w,?_,?_⟩
  · intro i
    constructor
    intro c
    obtain ⟨tag,_,e⟩ := hw (2*i+1)
    have h := e c
    cases he : tag c with
    | none => rw [he,BaseStage.deg] at h; omega
    | some j => rw [he,dim] at h; omega
  obtain ⟨tag,inj,e⟩ := hw (deg r k)
  have pick (c : Cell (A.level r) (deg r k)) : ∃ j, tag c = some j := by
    cases he : tag c with
    | none =>
      have h := e c
      rw [he,BaseStage.deg,deg] at h
      omega
    | some j => exact ⟨j,rfl⟩
  choose j hj using pick
  have valid (c) : weight (labelWord (M.label (j c))) = k ∧
      ThomHomologySpec.length (labelWord (M.label (j c))) ≤ r := by
    have h := e c
    rw [hj,dim,deg] at h
    constructor
    · rw [labelWord,encode_weight,Fin.sum_ofFn]
      omega
    · simpa [labelWord] using encode_length (List.ofFn (parts (M.label (j c))))
  refine ⟨⟨fun c => ⟨_,valid c⟩,?_⟩⟩
  intro c d h
  have eq : j c = j d := M.label.injective (labelInjective (congrArg Subtype.val h))
  exact inj ((hj c).trans ((congrArg some eq).trans (hj d).symm))


theorem homologyBound (A : Utower) (r k : ℕ) (hr : 0 < r) :
    ∃ i : B A r k →ₗ[ℤ] (ThomHomologySpec.Mono r k →₀ ℤ), Function.Injective i := by
  obtain ⟨w,odd,⟨j⟩⟩ := cellBound A r k hr
  let := w
  let n := deg r k
  let X := ↥(A.level r)
  have hi := includeIso X n (odd (r+k))
  let i := (asIso ((homologyFunctor ℤ ℤ (n : ℤ)).map
    (skeletonToSpace X (n+1)))).toLinearEquiv.symm
  let p := skeletalProjection X ℤ ℤ n
  have hp := (ModuleCat.mono_iff_injective p).mp inferInstance
  obtain ⟨e⟩ := P202.Homology.cellularCellGroups X ℤ ℤ n
  refine ⟨(Finsupp.lmapDomain ℤ ℤ j).comp
    (e.toLinearMap.comp (p.hom.comp i.toLinearMap)),?_⟩
  exact (Finsupp.mapDomain_injective j.injective).comp
    (e.injective.comp (hp.comp i.injective))

abbrev Coordinates (A : Utower) :=
  ∀ r k, 0 < r → B A r k →ₗ[ℤ] (ThomHomologySpec.Mono r k →₀ ℤ)

def ReadsProducts (A : Utower) (R : ThomRingSpec.Ring A) (d : First A)
    (p : Coordinates A) : Prop :=
  (∀ i, p 1 i (by decide) (d i (oneWord i)) = Finsupp.single (oneWord i) 1) ∧
  ∀ r s k l hr hs (m : ThomHomologySpec.Mono r k) (n : ThomHomologySpec.Mono s l)
    (t : ThomHomologySpec.Mono (r+s) (k+l)), t.val = m.val + n.val →
    ∀ x y z, p r k hr x = Finsupp.single m 1 → p s l hs y = Finsupp.single n 1 →
    Product A R r s k l x y z →
      p (r+s) (k+l) (Nat.add_pos_left hr s) z = Finsupp.single t 1

lemma add_weight (m n : Exp) : weight (m+n) = weight m + weight n := by
  exact Finsupp.sum_add_index' (h := fun i a => (i+1)*a)
    (fun i => Nat.mul_zero _) (fun i => Nat.mul_add _)

lemma add_length (m n : Exp) :
    ThomHomologySpec.length (m+n) = ThomHomologySpec.length m + ThomHomologySpec.length n :=
  Finsupp.sum_add_index' (h := fun _ a => a) (fun _ => rfl) (fun _ _ _ => rfl)

lemma splitMono (r k : ℕ) (t : ThomHomologySpec.Mono (r+1) k) :
    ∃ a b, ∃ m : ThomHomologySpec.Mono r a, ∃ n : ThomHomologySpec.Mono 1 b,
      a+b = k ∧ t.val = m.val + n.val := by
  by_cases h : t.val = 0
  · have hk := t.property.1
    rw [h] at hk
    simp [weight] at hk
    subst k
    exact ⟨0,0,⟨0,by simp [weight,ThomHomologySpec.length]⟩,oneWord 0,rfl,
      by simp [oneWord,h]⟩
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr h
  let u : Exp := Finsupp.single i 1
  have hu : u ≤ t.val := by
    intro j
    by_cases e : i = j
    · subst j
      simpa [u] using Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    · simp [u,e]
  let m := t.val - u
  have eq : m + u = t.val := tsub_add_cancel_of_le hu
  have hm := t.property.2
  rw [← eq,add_length,show ThomHomologySpec.length u = 1 by
    simp [ThomHomologySpec.length,u]] at hm
  refine ⟨weight m,i+1,⟨m,rfl,by omega⟩,oneWord (i+1),?_,eq.symm⟩
  have hw := t.property.1
  rw [← eq,add_weight,show weight u = i+1 by simp [weight,u]] at hw
  exact hw


section Pairing
variable (A : Utower) (R : ThomRingSpec.Ring A) (d : First A) (p : Coordinates A)
  (h : ReadsProducts A R d p)
include h

lemma realizesWords (r : ℕ) (hr : 0 < r) (k : ℕ) (t : ThomHomologySpec.Mono r k) :
    ∃ v, p r k hr v = Finsupp.single t 1 := by
  induction r,hr using Nat.le_induction generalizing k with
  | base =>
    rw [oneWord_unique k t]
    exact ⟨_,h.1 k⟩
  | succ r hr ih =>
    obtain ⟨a,b,m,n,e,eq⟩ := splitMono r k t
    subst k
    obtain ⟨x,hx⟩ := ih a m
    rw [oneWord_unique b n] at eq
    obtain ⟨z,hz,_⟩ := product_unique A R r 1 a b x (d b (oneWord b))
    exact ⟨z,h.2 r 1 a b hr (by decide) m (oneWord b) t eq _ _ _ hx (h.1 b) hz⟩

lemma pairedBasis (r k : ℕ) (hr : 0 < r) :
    ∃ b : Module.Basis (ThomHomologySpec.Mono r k) ℤ (B A r k),
      b.repr.toLinearMap = p r k hr := by
  choose v hv using realizesWords A R d p h r hr k
  obtain ⟨i,hi⟩ := homologyBound A r k hr
  obtain ⟨b,hb⟩ := basis_of_pairing v i hi (p r k hr) hv
  refine ⟨b,b.ext ?_⟩
  intro m
  rw [LinearEquiv.coe_coe,b.repr_self,hb,hv]

theorem extension_of_pairing :
    ∃ b : Tables A, (∀ i, b 1 i (by decide) = d i) ∧ blocks A R b := by
  choose b hb using pairedBasis A R d p h
  have coord (r k hr) (m : ThomHomologySpec.Mono r k) :
      p r k hr (b r k hr m) = Finsupp.single m 1 := by
    rw [← hb]
    exact Module.Basis.repr_self _ _
  have inj (r k hr) : Function.Injective (p r k hr) := by
    rw [← hb]
    exact (b r k hr).repr.injective
  refine ⟨b,?_,?_⟩
  · intro i
    apply DFunLike.ext
    intro m
    rw [oneWord_unique i m]
    exact inj 1 i (by decide) ((coord _ _ _ _).trans (h.1 i).symm)
  intro r s k l hr hs m n
  let t : ThomHomologySpec.Mono (r+s) (k+l) := ⟨m.val+n.val,
    by rw [add_weight,m.property.1,n.property.1],
    by rw [add_length]; exact Nat.add_le_add m.property.2 n.property.2⟩
  obtain ⟨z,hz,_⟩ := product_unique A R r s k l (b r k hr m) (b s l hs n)
  have eq := h.2 r s k l hr hs m n t rfl _ _ _ (coord _ _ _ m) (coord _ _ _ n) hz
  have ez := inj _ _ (Nat.add_pos_left hr s) (eq.trans (coord _ _ _ t).symm)
  exact ⟨t,rfl,ez ▸ hz⟩

end Pairing

/-- A parenthesized product, with order and all rank slots retained in
its derivation. Neither associativity nor independence of order is assumed. -/
inductive WordClass (A : Utower) (R : ThomRingSpec.Ring A) (d : First A) :
    ∀ r k, ThomHomologySpec.Mono r k → B A r k → Prop
  | line (k : ℕ) : WordClass A R d 1 k (oneWord k) (d k (oneWord k))
  | join {r s k l} {m : ThomHomologySpec.Mono r k} {n : ThomHomologySpec.Mono s l}
      {t : ThomHomologySpec.Mono (r+s) (k+l)} {x y z}
      (left : WordClass A R d r k m x) (right : WordClass A R d s l n y)
      (sum : t.val = m.val + n.val) (prod : Product A R r s k l x y z) :
      WordClass A R d (r+s) (k+l) t z

lemma hasWord (A : Utower) (R : ThomRingSpec.Ring A) (d : First A)
    (r : ℕ) (hr : 0 < r) (k : ℕ) (t : ThomHomologySpec.Mono r k) :
    ∃ x, WordClass A R d r k t x := by
  induction r,hr using Nat.le_induction generalizing k with
  | base =>
    rw [oneWord_unique k t]
    exact ⟨_,.line k⟩
  | succ r hr ih =>
    obtain ⟨a,b,m,n,e,eq⟩ := splitMono r k t
    subst k
    obtain ⟨x,hx⟩ := ih a m
    rw [oneWord_unique b n] at eq
    obtain ⟨z,hz,_⟩ := product_unique A R r 1 a b x (d b (oneWord b))
    exact ⟨z,.join hx (.line b) eq hz⟩

lemma reads_of_words (A : Utower) (R : ThomRingSpec.Ring A) (d : First A)
    (p : Coordinates A)
    (test : ∀ r k hr t x, WordClass A R d r k t x → p r k hr x = Finsupp.single t 1) :
    ReadsProducts A R d p := by
  have word (r k hr t x) (hx : p r k hr x = Finsupp.single t 1) :
      WordClass A R d r k t x := by
    choose v hv using hasWord A R d r hr k
    obtain ⟨i,hi⟩ := homologyBound A r k hr
    obtain ⟨b,hb⟩ := basis_of_pairing v i hi (p r k hr)
      (fun j => test r k hr j _ (hv j))
    have eq : (b.repr.toLinearMap) = p r k hr := by
      apply b.ext
      intro j
      rw [LinearEquiv.coe_coe,b.repr_self,hb,test _ _ _ _ _ (hv j)]
    have e : x = v t := b.repr.injective (show b.repr.toLinearMap x =
        b.repr.toLinearMap (v t) by rw [eq,hx,test _ _ _ _ _ (hv t)])
    exact e.symm ▸ hv t
  refine ⟨fun i => test _ _ _ _ _ (.line i),?_⟩
  intro r s k l hr hs m n t ht x y z hx hy hz
  exact test _ _ _ _ _ (.join (word _ _ _ _ _ hx) (word _ _ _ _ _ hy) ht hz)

def wordPairing : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ (c : RankOneSpec.Coordinate A R) x, Positive x →
      ∀ d, Normalized A R c x d → ∃ p : Coordinates A,
        ∀ r k hr t v, WordClass A R d r k t v → p r k hr v = Finsupp.single t 1

theorem calculation_of_wordPairing (pairing : wordPairing) : ThomHomologySpec.calculation := by
  apply calculation_of_extension
  intro A R fin bl comp swap c x hx d hd
  obtain ⟨p,hp⟩ := pairing A R fin bl comp swap c x hx d hd
  exact extension_of_pairing A R d p (reads_of_words A R d p hp)


open P202Specs.AlexanderWhitney
open JointGeometry.Homology.Specs (homologyCross)
open P202Specs.UniversalCoefficientsCohomology (evaluation)

section Evaluation
variable {X Y : TopCat.{0}} {n m : ℕ}

abbrev evZ (X : TopCat.{0}) (n : ℕ) : H ℤ X n →ₗ[ℤ] (HZ X n →ₗ[ℤ] ℤ) :=
  evaluation ℤ ℤ (ordinaryComplex ℤ ℤ X) n

def integrate (z : HZ X n) : HStar ℤ X →+ ℤ where
  toFun a := evZ X n (a n) z
  map_zero' := by simp
  map_add' a b := by simp

lemma integrate_of (z : HZ X n) (a : H ℤ X n) :
    integrate z (DirectSum.of _ n a) = evaluation ℤ ℤ (ordinaryComplex ℤ ℤ X) n a z := by
  simp [integrate,evZ]
  rfl

lemma integrate_other (z : HZ X n) (a : H ℤ X m) (e : n ≠ m) :
    integrate z (DirectSum.of _ m a) = 0 := by
  simp [integrate,DirectSum.of_eq_of_ne _ _ _ e]

lemma integrate_pull (μ : Cups) (f : X ⟶ Y) (z : HZ X n) (a : HStar ℤ Y) :
    integrate z (μ.pullback f a) = integrate ((homologyFunctor ℤ ℤ n).map f z) a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | of i a =>
    rw [μ.pullback_homogeneous]
    by_cases h : n = i
    · subst i
      rw [integrate_of,integrate_of]
      exact JointTopology.ProjectiveRing.DualLine.nat_eval f n a z
    · rw [integrate_other _ _ h,integrate_other _ _ h]

abbrev crossZ (z : HZ X n) (w : HZ Y m) : HZ (productSpace X Y) (n+m) :=
  homologyCross ℤ X Y n m (z ⊗ₜ[ℤ] w)

lemma integrate_cross_off (μ : Cups) (p q : ℕ) (a : H ℤ X p) (b : H ℤ Y q)
    (z : HZ X n) (w : HZ Y m) (e : n+m = p+q) (ne : n ≠ p) :
    integrate (crossZ z w) (DirectSum.of _ (p+q)
      ((μ.ring (productSpace X Y)).product p q
        (hPullback ℤ (firstProjection X Y) p a) (hPullback ℤ (secondProjection X Y) q b))) = 0 := by
  let i : Diagonal (p+q) := ⟨(n,m),e⟩
  have hi : i ≠ ⟨(p,q),rfl⟩ := fun he => ne (congrArg (fun j => j.val.1) he)
  have h := P202.DeRhamRing.externalCup_evaluation_offDiagonal ℤ p q
    (P202.EilenbergZilber.externalProductData ℤ) (μ.ring _) a b i hi z w
  have cast_eq (v : HZ (productSpace X Y) (n+m)) (c : H ℤ (productSpace X Y) (p+q)) :
      integrate v (DirectSum.of _ (p+q) c) =
        evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (productSpace X Y)) (p+q : ℕ) c
          (e ▸ v : HZ (productSpace X Y) (p+q)) := by
    clear h hi i
    generalize p+q = j at e c ⊢
    subst j
    exact integrate_of _ _
  rw [cast_eq]
  exact h

lemma integrate_cross (μ : Cups) (z : HZ X n) (w : HZ Y m)
    (a : HStar ℤ X) (b : HStar ℤ Y) :
    letI := (μ.ring (productSpace X Y)).gradedRing
    integrate (crossZ z w) (μ.pullback (firstProjection X Y) a *
      μ.pullback (secondProjection X Y) b) = integrate z a * integrate w b := by
  let := (μ.ring (productSpace X Y)).gradedRing
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add,add_mul,ha,ha']
  | of p a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add,mul_add,hb,hb']
    | of q b =>
      rw [μ.pullback_homogeneous,μ.pullback_homogeneous,DirectSum.of_mul_of,
        (μ.ring _).product_eq]
      by_cases e : n+m = p+q
      · by_cases h : n = p
        · subst p
          obtain rfl := Nat.add_left_cancel e
          rw [integrate_of,integrate_of,integrate_of]
          exact P202.DeRhamRing.externalCup_evaluation ℤ n m
            (P202.EilenbergZilber.externalProductData ℤ) (μ.ring _) a b z w
        · rw [integrate_cross_off μ p q a b z w e h,integrate_other z a h,zero_mul]
      · rw [integrate_other _ _ e]
        by_cases h : n = p
        · rw [integrate_other w b (by omega),mul_zero]
        · rw [integrate_other z a h,zero_mul]

open P202Specs.EilenbergZilber
lemma cross_natural {X' Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (z : HZ X n) (w : HZ Y m) :
    (homologyFunctor ℤ ℤ ((n+m : ℕ) : ℤ)).map (productMap f g) (crossZ z w) =
      crossZ ((homologyFunctor ℤ ℤ n).map f z) ((homologyFunctor ℤ ℤ m).map g w) := by
  let E := P202.EilenbergZilber.externalProductData ℤ
  have nat {V W : TopCat.{0}} (j : V ⟶ W) (t : ℕ) (u : HZ V t) :
      (ordinaryHomologyIso ℤ W t).hom ((homologyFunctor ℤ ℤ t).map j u) =
      HomologicalComplex.homologyMap (chainMap ℤ ℤ j) t ((ordinaryHomologyIso ℤ V t).hom u) :=
    ConcreteCategory.congr_hom (P202.TopologicalKunneth.ordinaryHomologyIso_natural ℤ j t) u
  have formula {V W : TopCat.{0}} (a : HZ V n) (b : HZ W m) :
      (ordinaryHomologyIso ℤ (productSpace V W) (n+m)).hom (crossZ a b) =
        E.map V W n m ((ordinaryHomologyIso ℤ V n).hom a ⊗ₜ[ℤ]
          (ordinaryHomologyIso ℤ W m).hom b) := by
    unfold crossZ homologyCross P202Specs.TopologicalKunneth.ordinaryExternal
    exact ConcreteCategory.congr_hom (ordinaryHomologyIso ℤ (productSpace V W) (n+m)).inv_hom_id _
  apply (ModuleCat.mono_iff_injective (ordinaryHomologyIso ℤ (productSpace X' Y') (n+m)).hom).mp
    inferInstance
  rw [nat,formula,formula,nat,nat]
  have h := DFunLike.congr_fun (E.naturality f g n m)
    ((ordinaryHomologyIso ℤ X n).hom z ⊗ₜ[ℤ] (ordinaryHomologyIso ℤ Y m).hom w)
  simp only [LinearMap.comp_apply,TensorProduct.map_tmul] at h
  exact h
end Evaluation

section Products
variable {A : Utower}

abbrev pushZ {V W : TopCat.{0}} {n : ℕ} (f : V ⟶ W) (z : HZ V n) : HZ W n :=
  (homologyFunctor ℤ ℤ (n : ℤ)).map f z

/-- Apply the block product to any continuous lift of the pair of maps.
Suspension uses this with a compact sphere and an arbitrary Thom level. -/
lemma block_push_of_lift {r s k l : ℕ} {X Y : TopCat.{0}} (R : ThomRingSpec.Ring A)
    (f : X ⟶ T A r) (g : Y ⟶ T A s)
    (L : productSpace X Y ⟶ (Spaces.product (A.level r) (A.level s)).space)
    (hL : L ≫ (SmashSpec.forgetK (A.level r) (A.level s)).map = productMap f g)
    (a : HZ X (deg r k)) (b : HZ Y (deg s l)) (z : B A (r+s) (k+l))
    (h : Product A R r s k l (pushZ f a) (pushZ g b) z) :
    HEq (pushZ (L ≫ blockMorphism R r s) (crossZ a b)) z := by
  obtain ⟨hi,u,hu,hz⟩ := h
  let F := homologyFunctor ℤ ℤ ((deg r k + deg s l : ℕ) : ℤ)
  let j := (SmashSpec.forgetK (A.level r) (A.level s)).map
  have eq : F.map L (crossZ a b) = u := by
    apply (ModuleCat.mono_iff_injective (F.map j)).mp inferInstance
    rw [← ConcreteCategory.comp_apply,← F.map_comp,hL]
    exact (cross_natural f g a b).trans hu.symm
  unfold pushZ
  rw [Functor.map_comp,ConcreteCategory.comp_apply]
  exact (heq_of_eq (congrArg (fun v => F.map (blockMorphism R r s) v) eq)).trans hz

end Products

section Compact
variable {A : Utower} {r s k l : ℕ} {X Y : TopCat.{0}} [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y]

def blockLift (f : X ⟶ T A r) (g : Y ⟶ T A s) :
    productSpace X Y ⟶ (Spaces.product (A.level r) (A.level s)).space :=
  let K : CompHaus.{0} := CompHaus.of (X × Y)
  @TopCat.ofHom (productSpace X Y) (Spaces.product (A.level r) (A.level s)).space _ _
    ⟨fun p => (f p.1,g p.2),@continuous_to_kification (A.level r × A.level s)
      instTopologicalSpaceProd K (productMap f g).hom⟩

def blockMap (R : ThomRingSpec.Ring A) (f : X ⟶ T A r) (g : Y ⟶ T A s) :
    productSpace X Y ⟶ T A (r+s) :=
  blockLift f g ≫ blockMorphism R r s

lemma block_push (R : ThomRingSpec.Ring A) (f : X ⟶ T A r) (g : Y ⟶ T A s)
    (a : HZ X (deg r k)) (b : HZ Y (deg s l)) (z : B A (r+s) (k+l))
    (h : Product A R r s k l (pushZ f a) (pushZ g b) z) :
    HEq (pushZ (blockMap R f g) (crossZ a b)) z :=
  block_push_of_lift R f g (blockLift f g) rfl a b z h

end Compact

open ProjectiveRingSpec
abbrev CPstage (i : ℕ) := X ℂ (i+1)
abbrev inclStage (i : ℕ) : CPstage i ⟶ limitSpace := TopCat.ofHom (stage (i+1))

variable {A : Utower} {R : ThomRingSpec.Ring A}
def lineMap (c : RankOneSpec.Coordinate A R) (i : ℕ) : CPstage i ⟶ T A 1 :=
  inclStage i ≫ TopCat.ofHom (⟨fun q => c.zero (c.dual q),
    c.zero.continuous.comp c.dual.continuous⟩ : C(RankOneSpec.P,A.level 1))

def roots (μ : Cups) {X Y : TopCat.{0}} {r s : ℕ} (a : Fin r → HStar ℤ X)
    (b : Fin s → HStar ℤ Y) : Fin (r+s) → HStar ℤ (productSpace X Y) :=
  Fin.append (fun j => μ.pullback (firstProjection X Y) (a j))
    (fun j => μ.pullback (secondProjection X Y) (b j))

def firstRoot (μ : Cups) (x : H ℤ limitSpace 2) (i : ℕ) : Fin 1 → HStar ℤ (CPstage i) :=
  fun _ => μ.pullback (inclStage i) (DirectSum.of _ 2 x)

inductive Split (c : RankOneSpec.Coordinate A R) (μ : Cups) (x : H ℤ limitSpace 2) :
    ∀ (r : ℕ) (X : TopCat.{0}), (X ⟶ T A r) → (Fin r → HStar ℤ X) → Prop
  | line (i : ℕ) : Split c μ x 1 (CPstage i) (lineMap c i) (firstRoot μ x i)
  | join {r s : ℕ} {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
      {f : X ⟶ T A r} {g : Y ⟶ T A s} {a b}
      (left : Split c μ x r X f a) (right : Split c μ x s Y g b) :
      Split c μ x (r+s) (productSpace X Y) (blockMap R f g) (roots μ a b)

/-- Ordered product of powers, including the Euler factor for each root. -/
def powers (μ : Cups) {X : TopCat.{0}} {r : ℕ} (a : Fin r → HStar ℤ X) (v : Fin r → ℕ) :=
  letI := (μ.ring X).gradedRing
  (List.ofFn fun i => (a i)^(v i + 1)).prod

lemma powers_join (μ : Cups) {X Y : TopCat.{0}} {r s : ℕ} (a : Fin r → HStar ℤ X)
    (b : Fin s → HStar ℤ Y) (v : Fin (r+s) → ℕ) :
    letI := (μ.ring (productSpace X Y)).gradedRing
    powers μ (roots μ a b) v =
      μ.pullback (firstProjection X Y) (powers μ a (v ∘ Fin.castAdd s)) *
      μ.pullback (secondProjection X Y) (powers μ b (v ∘ Fin.natAdd r)) := by
  let := (μ.ring X).gradedRing
  let := (μ.ring Y).gradedRing
  let := (μ.ring (productSpace X Y)).gradedRing
  unfold powers
  rw [List.ofFn_add,List.prod_append,map_list_prod,map_list_prod]
  simp [roots,List.map_ofFn,Function.comp_def]
  rfl

lemma line_push (c : RankOneSpec.Coordinate A R) (i : ℕ) (z : HZ (CPstage i) (2*(i+1))) :
    pushZ (lineMap c i) z =
      pushZ (TopCat.ofHom (⟨c.h,c.h.continuous⟩ : C(RankOneSpec.P,A.level 1)))
        (pushZ (inclStage i) z) := by
  let f : limitSpace ⟶ T A 1 := TopCat.ofHom (⟨fun q => c.zero (c.dual q),
    c.zero.continuous.comp c.dual.continuous⟩ : C(RankOneSpec.P,A.level 1))
  let g : limitSpace ⟶ T A 1 := TopCat.ofHom (⟨c.h,c.h.continuous⟩ : C(RankOneSpec.P,A.level 1))
  let H : TopCat.Homotopy f g := ⟨c.H,c.start,c.finish⟩
  change pushZ (inclStage i ≫ f) z = pushZ g (pushZ _ z)
  unfold pushZ
  rw [Functor.map_comp,ConcreteCategory.comp_apply,(P202.PrismHomotopy.homology ℤ ℤ H _).1]


def Detects (μ : Cups) {r n : ℕ} {X : TopCat.{0}} (a : Fin r → HStar ℤ X)
    (z : HZ X n) (u : Fin r → ℕ) : Prop :=
  ∀ v, integrate z (powers μ a v) = if v = u then 1 else 0

lemma detects_join {μ : Cups} {r s n m : ℕ} {X Y : TopCat.{0}}
    {a : Fin r → HStar ℤ X} {b : Fin s → HStar ℤ Y}
    {z : HZ X n} {w : HZ Y m} {u : Fin r → ℕ} {v : Fin s → ℕ}
    (hu : Detects μ a z u) (hv : Detects μ b w v) :
    Detects μ (roots μ a b) (crossZ z w) (Fin.append u v) := by
  intro t
  rw [powers_join,integrate_cross,hu,hv]
  have eq : t = Fin.append u v ↔ t ∘ Fin.castAdd s = u ∧ t ∘ Fin.natAdd r = v := by
    constructor
    · rintro rfl
      exact ⟨funext (Fin.append_left u v),funext (Fin.append_right u v)⟩
    · rintro ⟨rfl,rfl⟩
      exact Fin.append_castAdd_natAdd.symm
  simp only [eq]
  split_ifs <;> first | rfl | simp_all

lemma detects_line (μ : Cups) (x : H ℤ limitSpace 2) (hx : Positive x)
    (i : ℕ) (z : HZ (CPstage i) (2*(i+1))) (hz : Dual μ x i (pushZ (inclStage i) z)) :
    Detects μ (firstRoot μ x i) z (fun _ => i) := by
  let := (μ.ring limitSpace).gradedRing
  let := (μ.ring (CPstage i)).gradedRing
  intro v
  have he : powers μ (firstRoot μ x i) v =
      μ.pullback (inclStage i) (power μ x (v 0+1)) := by
    simp [powers,firstRoot,power,List.ofFn_succ]
  rw [he,integrate_pull]
  split
  · rename_i e
    subst v
    obtain ⟨a,ha,ev⟩ := hz
    unfold power
    rw [ha,integrate_of]
    exact ev
  · rename_i e
    have ne : v 0 ≠ i := fun h => e (funext fun j => (congrArg v (Subsingleton.elim j 0)).trans h)
    obtain ⟨_,⟨S⟩,_⟩ := ComplexProjective.calculation
    obtain ⟨g,hg,hxg⟩ := hx
    have pres := ComplexProjective.infiniteOfFinite S μ x
      (ComplexProjective.finiteOfPositive μ x hg hxg)
    obtain ⟨a,_,ha⟩ := (pres (v 0+1)).2
    unfold power
    rw [ha,integrate_other _ _ (by omega)]

lemma encode_append (xs ys : List ℕ) : encode (xs ++ ys) = encode xs + encode ys := by
  induction xs with
  | nil => simp [encode]
  | cons j xs ih => cases j <;> simp [encode,ih,add_assoc]

lemma encode_join {r s : ℕ} (u : Fin r → ℕ) (v : Fin s → ℕ) :
    encode (List.ofFn (Fin.append u v)) = encode (List.ofFn u) + encode (List.ofFn v) := by
  rw [List.ofFn_add,encode_append]
  simp

lemma cpCompact (i : ℕ) : CompactSpace (CPstage i) := Schubert.compact_planes ℂ 1 _
lemma cpT2 (i : ℕ) : T2Space (CPstage i) := by
  obtain ⟨_,⟨S⟩,_⟩ := ComplexProjective.calculation
  obtain ⟨_,_,_,_,W,_⟩ := S.stages (i+1+1)
  change T2Space (Plane ℂ 1 ↑(i+1+1 : ℕ))
  infer_instance


def Realizes (c : RankOneSpec.Coordinate A R) (μ : Cups) (x : H ℤ limitSpace 2)
    {r k : ℕ} (t : ThomHomologySpec.Mono r k) (v : B A r k) : Prop :=
  ∃ (X : TopCat.{0}) (_ : CompactSpace X) (_ : T2Space X)
    (f : X ⟶ T A r) (a : Fin r → HStar ℤ X) (z : HZ X (deg r k)) (u : Fin r → ℕ),
    Split c μ x r X f a ∧ Detects μ a z u ∧ encode (List.ofFn u) = t.val ∧ pushZ f z = v

lemma regrade {μ : Cups} {X Y : TopCat.{0}} {r n m : ℕ} (h : n = m)
    (f : X ⟶ Y) (a : Fin r → HStar ℤ X) (u : Fin r → ℕ) (z : HZ X n) (v : HZ Y m)
    (hz : Detects μ a z u) (hv : HEq (pushZ f z) v) :
    ∃ w : HZ X m, Detects μ a w u ∧ pushZ f w = v := by
  subst m
  exact ⟨z,hz,eq_of_heq hv⟩

lemma realizeWord (c : RankOneSpec.Coordinate A R) (μ : Cups) (x : H ℤ limitSpace 2)
    (hx : Positive x) (d : First A) (hd : Normalized A R c x d)
    {r k : ℕ} {t : ThomHomologySpec.Mono r k} {v : B A r k} (h : WordClass A R d r k t v) :
    Realizes c μ x t v := by
  induction h with
  | line i =>
    obtain ⟨y,hy,he⟩ := hd i
    obtain ⟨_,⟨S⟩,_⟩ := ComplexProjective.calculation
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (by have := homStable S (i+1) (2*(i+1)) le_rfl
          exact (inferInstance : Epi ((homologyFunctor ℤ ℤ (2*(i+1) : ℕ)).map (inclStage i)))) y
    obtain ⟨w,hw,hv⟩ := regrade (m := deg 1 i) (by unfold deg; omega)
      (lineMap c i) _ _ z _ (detects_line μ x hx i z (hy μ))
      ((heq_of_eq (line_push c i z)).trans he)
    refine ⟨CPstage i,cpCompact i,cpT2 i,_,_,w,_,.line i,hw,?_,hv⟩
    cases i <;> simp [List.ofFn_succ,encode,oneWord]
  | @join r s k l m n t v w z _ _ sum prod ih jh =>
    obtain ⟨X,hX,tX,f,a,u,i,hf,hu,hi,rfl⟩ := ih
    obtain ⟨Y,hY,tY,g,b,v',j,hg,hv,hj,rfl⟩ := jh
    obtain ⟨z',hz',ez'⟩ := regrade (m := deg (r+s) (k+l)) (by unfold deg; omega)
      (blockMap R f g) _ _ (crossZ u v') z (detects_join hu hv) (block_push R f g u v' z prod)
    refine ⟨productSpace X Y,show CompactSpace (X × Y) from inferInstance,
      show T2Space (X × Y) from inferInstance,_,_,z',_,.join hf hg,hz',?_,ez'⟩
    rw [encode_join,hi,hj,sum]

/-- Sum over distinct ordered exponent vectors for a single partition.
Zero parts are allowed. Repeated parts do not produce a factorial. -/
def arrangements {r k : ℕ} (m : ThomHomologySpec.Mono r k) : Finset (Fin r → ℕ) :=
  (Finset.univ.image (fun v : Fin r → Fin (k+1) => fun j => (v j).val)).filter
    (fun v => encode (List.ofFn v) = m.val)

lemma mem_arrangements {r k : ℕ} (m : ThomHomologySpec.Mono r k) (v : Fin r → ℕ) :
    v ∈ arrangements m ↔ encode (List.ofFn v) = m.val := by
  rw [arrangements,Finset.mem_filter,and_iff_right_iff_imp]
  intro e
  have sum : ∑ i, v i = k := by rw [← Fin.sum_ofFn,← encode_weight,e,m.property.1]
  have bound (j) : v j ≤ k :=
    (Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans sum.le
  exact Finset.mem_image.mpr ⟨fun j => ⟨v j,Nat.lt_succ_of_le (bound j)⟩,Finset.mem_univ _,rfl⟩

def symmetricTest (μ : Cups) {X : TopCat.{0}} {r k : ℕ}
    (m : ThomHomologySpec.Mono r k) (a : Fin r → HStar ℤ X) :=
  ∑ v ∈ arrangements m, powers μ a v

lemma integrate_test {μ : Cups} {X : TopCat.{0}} {r k n : ℕ}
    {a : Fin r → HStar ℤ X} {z : HZ X n} {u : Fin r → ℕ}
    (h : Detects μ a z u) (t m : ThomHomologySpec.Mono r k)
    (e : encode (List.ofFn u) = t.val) :
    integrate z (symmetricTest μ m a) = (Finsupp.single t (1 : ℤ)) m := by
  classical
  unfold symmetricTest
  rw [map_sum]
  unfold Detects at h
  simp only [h,Finset.sum_ite_eq',mem_arrangements,e,Finsupp.single_apply,Subtype.val_inj]

/-- Cohomology classes to be constructed using Chern classes. Only their
restrictions to products of finite projective spaces are needed. -/
def testLifts (c : RankOneSpec.Coordinate A R) (μ : Cups) (x : H ℤ limitSpace 2) : Prop :=
  ∀ r k, 0 < r → ∀ m : ThomHomologySpec.Mono r k,
    ∃ h : HStar ℤ (T A r), ∀ X f a, Split c μ x r X f a →
      μ.pullback f h = symmetricTest μ m a

lemma pairing_of_lifts (c : RankOneSpec.Coordinate A R) (μ : Cups) (x : H ℤ limitSpace 2)
    (hx : Positive x) (d : First A) (hd : Normalized A R c x d) (lift : testLifts c μ x) :
    ∃ p : Coordinates A, ∀ r k hr t v, WordClass A R d r k t v →
      p r k hr v = Finsupp.single t 1 := by
  choose h hh using lift
  let C : Coordinates A := fun r k hr =>
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (ThomHomologySpec.Mono r k)).symm.toLinearMap.comp
      (LinearMap.pi fun m => evZ (T A r) (deg r k) (h r k hr m (deg r k)))
  refine ⟨C,?_⟩
  intro r k hr t v hv
  obtain ⟨X,_,_,f,a,z,u,hf,hz,hu,rfl⟩ := realizeWord c μ x hx d hd hv
  ext m
  change integrate (pushZ f z) (h r k hr m) = _
  rw [show integrate (pushZ f z) (h r k hr m) =
    integrate z (μ.pullback f (h r k hr m)) from (integrate_pull μ f z _).symm,
    hh r k hr m X f a hf]
  exact integrate_test hz t m hu

def lifts : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ (c : RankOneSpec.Coordinate A R) x, Positive x → ∃ μ, testLifts c μ x

theorem calculation_of_lifts (h : lifts) : ThomHomologySpec.calculation := by
  apply calculation_of_wordPairing
  intro A R fin bl comp swap c x hx d hd
  obtain ⟨μ,t⟩ := h A R fin bl comp swap c x hx
  exact pairing_of_lifts c μ x hx d hd t

section Orbit
open MvPolynomial
variable {r k : ℕ}

def orbitPoly (m : ThomHomologySpec.Mono r k) : MvPolynomial (Fin r) ℤ :=
  ∑ v ∈ arrangements m, ∏ j, MvPolynomial.X j ^ v j

lemma encode_perm {l l' : List ℕ} (h : l.Perm l') : encode l = encode l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => cases a <;> simp [encode,ih]
  | swap a b l => cases a <;> cases b <;> simp [encode,add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

lemma orbit_symmetric (m : ThomHomologySpec.Mono r k) : (orbitPoly m).IsSymmetric := by
  intro e
  unfold orbitPoly
  rw [map_sum]
  refine Finset.sum_bij' (fun v _ => v ∘ e.symm) (fun v _ => v ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_arrangements,encode_perm (Equiv.Perm.ofFn_comp_perm e.symm v)]
    exact (mem_arrangements _ _).mp hv
  · intro v hv
    rw [mem_arrangements,encode_perm (Equiv.Perm.ofFn_comp_perm e v)]
    exact (mem_arrangements _ _).mp hv
  · intro v _
    ext j
    simp
  · intro v _
    ext j
    simp
  · intro v _
    rw [map_prod]
    refine Fintype.prod_equiv e _ _ ?_
    intro i
    simp

lemma orbit_expression (m : ThomHomologySpec.Mono r k) :
    ∃ P : MvPolynomial (Fin r) ℤ,
      aeval (fun i : Fin r => esymm (Fin r) ℤ (i.val+1)) P = orbitPoly m := by
  obtain ⟨P,h⟩ := esymmAlgHom_surjective (σ := Fin r) ℤ (n := r) (by simp)
    ⟨orbitPoly m,orbit_symmetric m⟩
  exact ⟨P,(esymmAlgHom_apply P).symm.trans (congrArg Subtype.val h)⟩

end Orbit


section Roots
open MvPolynomial
variable {μ : Cups} {X : TopCat.{0}} {r k : ℕ} {x : H ℤ limitSpace 2}
  {c : RankOneSpec.Coordinate A R} {f : X ⟶ T A r} {a : Fin r → HStar ℤ X}

lemma Split.degreeTwo (h : Split c μ x r X f a) :
    ∀ j, ∃ b : H ℤ X 2, a j = DirectSum.of _ 2 b := by
  induction h with
  | line i => exact fun j => ⟨_,μ.pullback_homogeneous _ _ _⟩
  | @join r s X Y _ _ _ _ f g u v _ _ ih jh =>
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      obtain ⟨b,hb⟩ := ih i
      unfold roots
      rw [Fin.append_left,hb]
      exact ⟨_,μ.pullback_homogeneous _ _ _⟩
    · intro i
      obtain ⟨b,hb⟩ := jh i
      unfold roots
      rw [Fin.append_right,hb]
      exact ⟨_,μ.pullback_homogeneous _ _ _⟩

lemma centralTwo (μ : Cups) (b : H ℤ X 2) :
    letI := (μ.ring X).gradedRing
    DirectSum.of _ 2 b ∈ Subring.center (HStar ℤ X) := by
  let := (μ.ring X).gradedRing
  apply Subring.mem_center_iff.mpr
  intro y
  induction y using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => rw [add_mul,mul_add,hu,hv]
  | of i z =>
    rw [DirectSum.of_mul_of,DirectSum.of_mul_of,(μ.ring X).product_eq,(μ.ring X).product_eq]
    apply DirectSum.of_eq_of_gradedMonoid_eq
    have e : (-1 : ℤ)^(i*2) = 1 := by rw [Nat.mul_comm,pow_mul]; simp
    simpa only [e,one_zsmul] using (μ.ring X).graded_commutative i 2 z b

abbrev PolynomialMap (μ : Cups) (r : ℕ) (X : TopCat.{0}) :=
  letI := (μ.ring X).gradedRing
  MvPolynomial (Fin r) ℤ →+* HStar ℤ X

lemma Split.evaluate (h : Split c μ x r X f a) :
    ∃ F : PolynomialMap μ r X, ∀ i, F (MvPolynomial.X i) = a i := by
  let := (μ.ring X).gradedRing
  choose b hb using h.degreeTwo
  let Z := Subring.center (HStar ℤ X)
  let w : Fin r → Z := fun i => ⟨_,centralTwo μ (b i)⟩
  refine ⟨Z.subtype.comp (aeval w).toRingHom,?_⟩
  intro i
  change ((aeval w (MvPolynomial.X i)) : Z).val = a i
  rw [aeval_X,hb]

def topPoly (r : ℕ) : MvPolynomial (Fin r) ℤ := ∏ i, MvPolynomial.X i

private lemma rhSum {B D ι : Type} [Ring B] [Ring D] (F : B →+* D) (s : Finset ι)
    (p : ι → B) : F (∑ i ∈ s, p i) = ∑ i ∈ s, F (p i) := map_sum F _ _
private lemma rhAdd {B D : Type} [Ring B] [Ring D] (F : B →+* D) (x y : B) :
    F (x+y) = F x + F y := map_add F x y
private lemma rhMul {B D : Type} [Ring B] [Ring D] (F : B →+* D) (x y : B) :
    F (x*y) = F x * F y := map_mul F x y
private lemma rhProd {B D : Type} [Ring B] [Ring D] (F : B →+* D) (l : List B) :
    F l.prod = (l.map F).prod := map_list_prod F _
private lemma rhPow {B D : Type} [Ring B] [Ring D] (F : B →+* D) (x : B) (n : ℕ) :
    F (x^n) = F x ^ n := map_pow F x n
set_option maxHeartbeats 500000
lemma eval_general {D : Type} [Ring D] (m : ThomHomologySpec.Mono r k)
    (F : MvPolynomial (Fin r) ℤ →+* D) (u : Fin r → D)
    (h : ∀ i, F (MvPolynomial.X i) = u i) :
    F (orbitPoly m * topPoly r) =
      ∑ v ∈ arrangements m, (List.ofFn fun i => u i ^ (v i + 1)).prod := by
  rw [orbitPoly,Finset.sum_mul]
  refine (rhSum F _ _).trans ?_
  apply Finset.sum_congr rfl
  intro v _
  unfold topPoly
  rw [← Finset.prod_mul_distrib,← Fin.prod_ofFn,rhProd F,List.map_ofFn]
  simp only [rhMul F,rhPow F,Function.comp_def,h,pow_succ]

lemma eval_orbit (m : ThomHomologySpec.Mono r k)
    (F : PolynomialMap μ r X) (h : ∀ i, F (MvPolynomial.X i) = a i) :
    F (orbitPoly m * topPoly r) = symmetricTest μ m a := by
  let := (μ.ring X).gradedRing
  exact eval_general m F a h

end Roots
section Local
open CategoryTheory.Limits P202Specs.MayerVietoris P202Specs.CohomologyExcisionMV

lemma localExtension (C : CoverPair.{0,0}) (n : ℕ) (a : H ℤ C.leftPair.space n)
    (ha : hPullback ℤ C.toLeft.map n a = 0) :
    ∃ b : H ℤ C.pair.space n, hPullback ℤ C.leftInclusion.map n b = a := by
  obtain ⟨_,_,_,_,⟨_,ex⟩,_⟩ := P202.CohomologyExcisionMV.mayer_vietoris.{0,0,0} ℤ ℤ
  have exactness := (ex C n).exact 0 (by decide)
  let i : ordinaryCohomology ℤ ℤ C.leftPair.space n ⟶ cohomologyMiddle ℤ ℤ C n := biprod.inl
  have hz : difference ℤ ℤ C n (i a) = 0 := by
    rw [← ConcreteCategory.comp_apply]
    unfold i difference
    rw [biprod.inl_desc]
    exact ha
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp exactness (i a) hz
  change restrictions ℤ ℤ C n b = i a at hb
  let p : cohomologyMiddle ℤ ℤ C n ⟶ ordinaryCohomology ℤ ℤ C.leftPair.space n := biprod.fst
  have e := congrArg (fun t => p t) hb
  dsimp only at e
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply] at e
  unfold i p restrictions at e
  rw [biprod.lift_fst,biprod.inl_fst] at e
  exact ⟨b,e⟩

lemma pull_component (μ : Cups) {X Y : TopCat.{0}} (f : X ⟶ Y)
    (a : HStar ℤ Y) (n : ℕ) :
    (μ.pullback f a) n = hPullback ℤ f n (a n) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add]
    change (μ.pullback f a) n + (μ.pullback f b) n = hPullback ℤ f n (a n + b n)
    rw [map_add,ha,hb]
  | of j a =>
    rw [μ.pullback_homogeneous]
    by_cases h : n = j
    · subst n
      simp
    · simp [DirectSum.of_eq_of_ne _ _ _ h]

lemma localStar (μ : Cups) (C : CoverPair.{0,0}) (a : HStar ℤ C.leftPair.space)
    (ha : μ.pullback C.toLeft.map a = 0) :
    ∃ b : HStar ℤ C.pair.space, μ.pullback C.leftInclusion.map b = a := by
  classical
  choose b hb using fun n => localExtension C n (a n) (by rw [← pull_component μ,ha]; rfl)
  refine ⟨∑ n ∈ a.support, DirectSum.of _ n (b n),?_⟩
  rw [map_sum]
  simp only [μ.pullback_homogeneous,hb]
  exact DirectSum.sum_support_of a

end Local

section Characteristic
open MvPolynomial

lemma pull_star_comp (μ : Cups) {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : HStar ℤ Z) : μ.pullback f (μ.pullback g a) = μ.pullback (f ≫ g) a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | of n a =>
    rw [μ.pullback_homogeneous,μ.pullback_homogeneous,μ.pullback_homogeneous]
    exact congrArg (DirectSum.of _ n) (ConcreteCategory.congr_hom
      ((ordinaryCohomologyFunctor ℤ ℤ (n : ℤ)).map_comp g.op f.op).symm a)

def elementary (r : ℕ) (i : Fin r) := esymm (Fin r) ℤ (i.val+1)

lemma substitute (μ : Cups) (r : ℕ) (Y : TopCat.{0}) (b : Fin r → HStar ℤ Y)
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ z : HStar ℤ Y, ∀ (X : TopCat.{0}) (g : X ⟶ Y) (F : PolynomialMap μ r X),
      (∀ i, μ.pullback g (b i) = F (elementary r i)) →
        μ.pullback g z = F (aeval (elementary r) P) := by
  let := (μ.ring Y).gradedRing
  induction P using MvPolynomial.induction_on with
  | C n =>
    refine ⟨(n : HStar ℤ Y),?_⟩
    intro X g F _
    let := (μ.ring X).gradedRing
    rw [map_intCast,aeval_C,algebraMap_int_eq,Int.coe_castRingHom,map_intCast]
  | add p q hp hq =>
    obtain ⟨z,hz⟩ := hp
    obtain ⟨w,hw⟩ := hq
    refine ⟨z+w,?_⟩
    intro X g F he
    let := (μ.ring X).gradedRing
    rw [map_add (μ.pullback g),map_add (aeval (R := ℤ) (elementary r)) p q,rhAdd F,hz X g F he,hw X g F he]
  | mul_X p i hp =>
    obtain ⟨z,hz⟩ := hp
    refine ⟨z * b i,?_⟩
    intro X g F he
    let := (μ.ring X).gradedRing
    rw [map_mul (μ.pullback g),map_mul (aeval (R := ℤ) (elementary r)) p (MvPolynomial.X i),rhMul F,aeval_X,hz X g F he,he]

/-- A local system of Chern classes on an open piece containing all
zero-section products. The top class must vanish on the overlap. -/
def LocalClasses (c : RankOneSpec.Coordinate A R) (μ : Cups) (x : H ℤ limitSpace 2)
    (r : ℕ) : Prop :=
  ∃ (U V : Set (T A r)) (ho : IsOpen U) (hp : IsOpen V) (hc : U ∪ V = univ),
    let D := P202Specs.MayerVietoris.CoverPair.ofSets.{0,0} ⟨T A r,∅⟩ U V ho hp hc
    ∃ (b : Fin r → HStar ℤ D.leftPair.space) (e : HStar ℤ D.leftPair.space),
      μ.pullback D.toLeft.map e = 0 ∧
      ∀ X f a, Split c μ x r X f a →
        ∃ (g : X ⟶ D.leftPair.space) (F : PolynomialMap μ r X),
          g ≫ D.leftInclusion.map = f ∧ (∀ i, F (MvPolynomial.X i) = a i) ∧
          (∀ i, μ.pullback g (b i) = F (elementary r i)) ∧ μ.pullback g e = F (topPoly r)

lemma testLifts_of_local {c : RankOneSpec.Coordinate A R} {μ : Cups} {x : H ℤ limitSpace 2}
    (h : ∀ r, 0 < r → LocalClasses c μ x r) : testLifts c μ x := by
  intro r k hr m
  obtain ⟨U,V,ho,hp,hc,b,e,zero,hb⟩ := h r hr
  let D := P202Specs.MayerVietoris.CoverPair.ofSets.{0,0} ⟨T A r,∅⟩ U V ho hp hc
  let := (μ.ring D.leftPair.space).gradedRing
  let := (μ.ring D.intersectionPair.space).gradedRing
  obtain ⟨P,hP⟩ := orbit_expression m
  obtain ⟨z,hz⟩ := substitute μ r D.leftPair.space b P
  obtain ⟨u,hu⟩ := localStar μ D (z*e) (by rw [map_mul,zero,mul_zero])
  refine ⟨u,?_⟩
  intro X f a hf
  let := (μ.ring X).gradedRing
  obtain ⟨g,F,hg,hF,he,ht⟩ := hb X f a hf
  rw [← hg,← pull_star_comp]
  change μ.pullback g (μ.pullback D.leftInclusion.map u) = _
  rw [hu,map_mul (μ.pullback g),hz X g F he,ht,← rhMul F]
  unfold elementary
  rw [hP]
  exact eval_orbit m F hF
end Characteristic

namespace Level
open Frames
variable (A : Utower) (r : ℕ)

def finitePart : Set (T A r) := {y | y ≠ A.pt r}
def zeros : Set (T A r) := {y | ∃ n, ∃ a : Frame ℂ r n, y = A.rep a 0}

lemma finOpen : IsOpen (finitePart A r) := by
  suffices IsClosed ({A.pt r} : Set (T A r)) from this.isOpen_compl
  apply ((A.U r).finalTopology _).mpr
  intro n
  let := A.haus r n
  have e : (A.U r).inc n ⁻¹' {A.pt r} = {∞} := by
    ext y
    change (A.U r).inc n y = A.pt r ↔ y = ∞
    rw [← A.basedInc r n, ((A.U r).emb n).injective.eq_iff]
  rw [e]
  exact isClosed_singleton

lemma avoids : A.pt r ∉ zeros A r := by
  rintro ⟨n,a,ha⟩
  exact ThomRing.rep_ne A a 0 ha.symm

lemma cover : finitePart A r ∪ (zeros A r)ᶜ = univ := by
  apply eq_univ_of_forall
  intro y
  by_cases h : y = A.pt r
  · exact Or.inr (h.symm ▸ avoids A r)
  · exact Or.inl h

lemma closedZeros : IsClosed (zeros A r) := by
  apply ((A.U r).finalTopology _).mpr
  intro n
  let := A.haus r n
  let := frameCompact (K := ℂ) (r := r) (N := n)
  let e : Frame ℂ r n → OnePoint (Utotal r n) :=
    fun a => OnePoint.some (evaluate (a,0))
  have ce : Continuous e := OnePoint.continuous_coe.comp
    ((Models.standard ℂ r n).ce.comp (continuous_id.prodMk continuous_const))
  have eq : (A.U r).inc n ⁻¹' zeros A r = range e := by
    ext y
    constructor
    · rintro ⟨m,b,hb⟩
      induction y using OnePoint.rec with
      | infty => exact (avoids A r ⟨m,b,(A.basedInc r n).symm.trans hb⟩).elim
      | coe y =>
        obtain ⟨⟨a,v⟩,rfl⟩ := evaluationSurj (Models.standard ℂ r n) Charts.span_surjective y
        have h := ThomRing.common A (a := a) (b := b) (v := v) (w := 0) hb
        have hv : a.eval v = b.eval 0 := congrArg (fun z => z.vector.val) h
        have h0 := a.inj (hv.trans ((map_zero b.eval).trans (map_zero a.eval).symm))
        subst v
        exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨n,a,rfl⟩
  rw [eq]
  exact (isCompact_range ce).isClosed

abbrev Total (r : ℕ) := Grass.Tautological ℂ r ⊤
def up {r n : ℕ} (z : Utotal r n) : Total r := ⟨extendPlane le_top z.base,z.vector⟩

lemma up_cont (n : ℕ) : Continuous (@up r n) := by
  apply continuous_coinduced_dom.mpr
  have e : Continuous (extend (s := ↑n) le_top : Frame ℂ r n → Stiefel ℂ r ⊤) :=
    continuous_iSup_rng (i := n) continuous_coinduced_rng
  have ce : Continuous (evaluate : Stiefel ℂ r ⊤ × Std ℂ r → Total r) := continuous_coinduced_rng
  exact ce.comp (e.prodMap (continuous_id (X := Std ℂ r)))

lemma present (x : finitePart A r) :
    ∃ n, ∃ a : Frame ℂ r n, ∃ v, x.val = A.rep a v := by
  exact (ThomRing.level_cases A (fun s n =>
    evaluationSurj (Models.standard ℂ s n) Charts.span_surjective) x.val).resolve_left x.property

def project (x : finitePart A r) : Total r :=
  let h := (present A r x).choose_spec
  up (r := r) (n := (present A r x).choose) (evaluate (h.choose,h.choose_spec.choose))

lemma project_rep (x : finitePart A r) {n : ℕ} (a : Frame ℂ r n) v
    (h : x.val = A.rep a v) : project A r x = up (r := r) (n := n) (evaluate (a,v)) := by
  let t := (present A r x).choose_spec
  have e := ThomRing.common A (a := t.choose) (b := a)
    (t.choose_spec.choose_spec.symm.trans h)
  exact congrArg up e

lemma project_cont : Continuous (project A r) := by
  apply continuous_def.mpr
  intro S hS
  let W := Subtype.val '' (project A r ⁻¹' S)
  have openW : IsOpen W := by
    rw [← isClosed_compl_iff]
    apply ((A.U r).finalTopology _).mpr
    intro n
    rw [preimage_compl,isClosed_compl_iff]
    have eq : (A.U r).inc n ⁻¹' W = OnePoint.some '' ((@up r n) ⁻¹' S) := by
      ext y
      induction y using OnePoint.rec with
      | infty =>
        rw [mem_preimage,A.basedInc]
        constructor
        · rintro ⟨x,_,hx⟩
          exact (x.property hx).elim
        · rintro ⟨z,_,e⟩
          exact (OnePoint.coe_ne_infty z e).elim
      | coe y =>
        obtain ⟨⟨a,v⟩,rfl⟩ := evaluationSurj (Models.standard ℂ r n) Charts.span_surjective y
        constructor
        · rintro ⟨x,hx,he⟩
          refine ⟨evaluate (a,v),?_,rfl⟩
          change up (r := r) (n := n) (evaluate (a,v)) ∈ S
          rw [← project_rep A r x a v he]
          exact hx
        · rintro ⟨z,hz,he⟩
          have ez := OnePoint.coe_injective he
          subst z
          let x : finitePart A r := ⟨A.rep a v,ThomRing.rep_ne A a v⟩
          exact ⟨x,show project A r x ∈ S by rw [project_rep A r x a v rfl]; exact hz,rfl⟩
    rw [eq]
    exact OnePoint.isOpenMap_coe _ (hS.preimage (up_cont r n))
  simpa [W] using openW.preimage (continuous_subtype_val (p := fun x => x ∈ finitePart A r))

variable {R : ThomRingSpec.Ring A}
lemma zero_mem (c : RankOneSpec.Coordinate A R) (q : RankOneSpec.P) :
    c.zero q ∈ zeros A 1 := by
  obtain ⟨a,rfl⟩ := Charts.span_surjective q
  obtain ⟨n,_,hz,hp⟩ := a.orth
  let b : Frame ℂ 1 n := ⟨a.eval,a.inj,n,le_rfl,hz,hp⟩
  exact ⟨n,b,c.section_eq n b⟩

lemma split_mem {c : RankOneSpec.Coordinate A R} {μ : Cups} {x : H ℤ limitSpace 2}
    {X : TopCat.{0}} {f : X ⟶ T A r} {a} (hf : Split c μ x r X f a) :
    ∀ t, f t ∈ zeros A r := by
  induction hf with
  | line i => exact fun t => zero_mem A c (c.dual (inclStage i t))
  | @join r s X Y _ _ _ _ f g a b left right ih jh =>
    intro t
    obtain ⟨n,u,hu⟩ := ih t.1
    obtain ⟨m,v,hv⟩ := jh t.2
    obtain ⟨L,i,h⟩ := R.product r s n m
    obtain ⟨w,_,hw⟩ := h u v
    refine ⟨L,w,?_⟩
    change R.mul r s (f t.1) (g t.2) = _
    rw [hu,hv,hw]
    apply congrArg (A.rep w)
    funext j
    cases j using Fin.addCases <;> simp

lemma vector_ne (x : finitePart A r) (h : x.val ∉ zeros A r) :
    (project A r x).vector.val ≠ 0 := by
  obtain ⟨n,a,v,e⟩ := present A r x
  rw [project_rep A r x a v e]
  intro hv
  have hv0 := a.inj ((show a.eval v = 0 from hv).trans (map_zero a.eval).symm)
  exact h ⟨n,a,hv0 ▸ e⟩


def pieces := P202Specs.MayerVietoris.CoverPair.ofSets.{0,0} ⟨T A r,∅⟩
  (finitePart A r) (zeros A r)ᶜ (finOpen A r) (closedZeros A r).isOpen_compl (cover A r)

def factorSplit {R : ThomRingSpec.Ring A} {c : RankOneSpec.Coordinate A R}
    {μ : Cups} {x : H ℤ limitSpace 2} {X : TopCat.{0}} {f : X ⟶ T A r} {a}
    (hf : Split c μ x r X f a) : X ⟶ TopCat.of (finitePart A r) :=
  TopCat.ofHom ⟨fun t => ⟨f t, fun e => avoids A r (e ▸ split_mem A r hf t)⟩,
    f.hom.continuous.subtype_mk _⟩

lemma overlap (t : (pieces A r).intersectionPair.space) :
    (project A r ((pieces A r).toLeft.map t)).vector.val ≠ 0 :=
  vector_ne A r _ t.property.2

lemma localClasses {R : ThomRingSpec.Ring A} {c : RankOneSpec.Coordinate A R}
    {μ : Cups} {x : H ℤ limitSpace 2}
    (b : Fin r → HStar ℤ (TopCat.of (finitePart A r))) (e : HStar ℤ (TopCat.of (finitePart A r)))
    (he : μ.pullback (pieces A r).toLeft.map e = 0)
    (hb : ∀ X f a (hf : Split c μ x r X f a) (F : PolynomialMap μ r X),
      (∀ i, F (MvPolynomial.X i) = a i) →
      (∀ i, μ.pullback (factorSplit A r hf) (b i) = F (elementary r i)) ∧
        μ.pullback (factorSplit A r hf) e = F (topPoly r)) :
    LocalClasses c μ x r := by
  refine ⟨_,_,finOpen A r,(closedZeros A r).isOpen_compl,cover A r,b,e,he,?_⟩
  intro X f a hf
  obtain ⟨F,hF⟩ := hf.evaluate
  exact ⟨factorSplit A r hf,F,rfl,hF,hb X f a hf F hF⟩

end Level

section Vieta
open Polynomial Characteristic ProjectiveFormula
open private relation_coefficient from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14

lemma vieta {r : ℕ} {D : Type} [Ring D] (F : MvPolynomial (Fin r) ℤ →+* D)
    (a : Fin r → D) (ha : ∀ i, F (MvPolynomial.X i) = a i) (j : Fin r) :
    ((List.finRange r).map fun i => Polynomial.X + Polynomial.C (a i)).prod.coeff j.val =
      F (MvPolynomial.esymm (Fin r) ℤ (r-j.val)) := by
  have h := MvPolynomial.prod_X_add_C_coeff ℤ (Fin r) j.val (by simp)
  rw [Fintype.card_fin] at h
  rw [← h,← Polynomial.coeff_map,← Fin.prod_ofFn,List.ofFn_eq_map,
    Polynomial.map_list_prod,List.map_map]
  simp only [Function.comp_def,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,ha]

lemma top_esymm (r : ℕ) : MvPolynomial.esymm (Fin r) ℤ r = topPoly r := by
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin r))
  rw [Finset.card_univ,Fintype.card_fin] at h
  rw [MvPolynomial.esymm,h,Finset.sum_singleton]
  rfl

variable (μ : Cups) {B : Type} [TopologicalSpace B]
def ci (V : JointTopology.VBundle ℂ B) (i : ℕ) : HStar ℤ (TopCat.of B) :=
  DirectSum.of _ (2*i) (chern μ V i)

lemma ci_split (V : JointTopology.VBundle ℂ B) (L : Fin V.rank → JointTopology.VBundle ℂ B)
    (s : LineSplitting V L) (F : PolynomialMap μ V.rank (TopCat.of B))
    (hF : ∀ i, F (MvPolynomial.X i) = ci μ (L i) 1) (k : ℕ)
    (hk : 0 < k) (hk' : k ≤ V.rank) :
    ci μ V k = F (MvPolynomial.esymm (Fin V.rank) ℤ k) := by
  let := (μ.ring (TopCat.of B)).gradedRing
  let j : Fin V.rank := ⟨V.rank-k,by omega⟩
  have e : V.rank-j.val = k := Nat.sub_sub_self hk'
  have hs := Characteristic.splitComplex μ V L s
  have law := (Characteristic.complex μ V).2.2.1 j
  rw [← e]
  unfold ci chern
  rw [law]
  exact (relation_coefficient _ j).symm.trans
    ((congrArg (fun p => Polynomial.coeff p j.val) hs).trans
      (vieta F (fun i => ci μ (L i) 1) hF j))


lemma ci_pullback (V : JointTopology.VBundle ℂ B) {X : TopCat.{0}} (g : X ⟶ TopCat.of B) (k : ℕ) :
    μ.pullback g (ci μ V k) = ci μ (V.pullback g.hom) k := by
  unfold ci
  rw [μ.pullback_homogeneous]
  exact congrArg (DirectSum.of _ (2*k)) ((Characteristic.complex μ V).2.2.2.2.2 g.hom k).symm

def HasRoots {r : ℕ} (V : JointTopology.VBundle ℂ B) (a : Fin r → HStar ℤ (TopCat.of B)) : Prop :=
  ∃ (h : V.rank = r) (L : Fin V.rank → JointTopology.VBundle ℂ B), Nonempty (LineSplitting V L) ∧
    ∀ i, ci μ (L i) 1 = a (Fin.cast h i)

lemma readRoots {r : ℕ} {V : JointTopology.VBundle ℂ B} {a : Fin r → HStar ℤ (TopCat.of B)}
    (s : HasRoots μ V a) (F : PolynomialMap μ r (TopCat.of B))
    (hF : ∀ i, F (MvPolynomial.X i) = a i) (k : ℕ) (hk : 0 < k) (hk' : k ≤ r) :
    ci μ V k = F (MvPolynomial.esymm (Fin r) ℤ k) := by
  obtain ⟨h,L,⟨l⟩,hl⟩ := s
  subst r
  exact ci_split μ V L l F (fun i => (hF i).trans (hl i).symm) k hk hk'

open Level
lemma local_of_bundle {c : RankOneSpec.Coordinate A R} {x : H ℤ limitSpace 2}
    {r : ℕ} (hr : 0 < r) (V : JointTopology.VBundle ℂ (finitePart A r))
    (he : ci μ (V.pullback (pieces A r).toLeft.map.hom) r = 0)
    (hb : ∀ X f a (hf : Split c μ x r X f a),
      HasRoots μ (V.pullback (factorSplit A r hf).hom) a) :
    LocalClasses c μ x r := by
  apply localClasses A r (fun i => ci μ V (i.val+1)) (ci μ V r)
  · exact (ci_pullback μ V (pieces A r).toLeft.map r).trans he
  intro X f a hf F hF
  have h := readRoots μ (hb X f a hf) F hF
  constructor
  · intro i
    exact (ci_pullback μ V (factorSplit A r hf) _).trans (h _ (Nat.succ_pos _) i.isLt)
  · rw [← top_esymm]
    exact (ci_pullback μ V (factorSplit A r hf) _).trans (h r hr le_rfl)

def TrivialSummand (V : JointTopology.VBundle ℂ B) (r : ℕ) : Prop :=
  ∃ W : JointTopology.VBundle ℂ B, W.rank < r ∧ V.rank = (W.sum (constW B 1)).rank ∧
    Nonempty (V.Iso (W.sum (constW B 1)))

lemma ci_zero {V : JointTopology.VBundle ℂ B} {r : ℕ} (s : TrivialSummand V r) :
    ci μ V r = 0 := by
  let := (μ.ring (TopCat.of B)).gradedRing
  obtain ⟨W,hw,hr,⟨e⟩⟩ := s
  have he : chern μ V r = chern μ (W.sum (constW B 1)) r :=
    ProjectiveIso.classes_eq e hr μ (by decide : 0 < 2) complex_scalarSign
      (Characteristic.complex μ V) (Characteristic.complex μ _) r
  have h : totalC μ (W.sum (constW B 1)) = totalC μ W * totalC μ (constW B 1) :=
    whitneyComplex μ W _
  rw [total_trivial,mul_one] at h
  unfold ci
  rw [he]
  unfold chern
  unfold totalC at h
  rw [← total_component _ _ _ (by decide),h,total_component _ _ _ (by decide),
    (Characteristic.complex μ W).2.2.2.2.1 r hw,map_zero]

/-- Geometric data needed to evaluate all product words. -/
def bundleData (c : RankOneSpec.Coordinate A R) (x : H ℤ limitSpace 2) (r : ℕ) : Prop :=
  ∃ V : JointTopology.VBundle ℂ (finitePart A r),
    TrivialSummand (V.pullback (pieces A r).toLeft.map.hom) r ∧
    ∀ X f a (hf : Split c μ x r X f a),
      HasRoots μ (V.pullback (factorSplit A r hf).hom) a

theorem calculation_of_bundles (h :
    ∀ (A : Utower) (R : ThomRingSpec.Ring A),
      A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
      ∀ (c : RankOneSpec.Coordinate A R) x, Positive x →
        ∃ μ, ∀ r, 0 < r → bundleData μ c x r) : ThomHomologySpec.calculation := by
  apply calculation_of_lifts
  intro A R fin bl comp swap c x hx
  obtain ⟨ν,t⟩ := h A R fin bl comp swap c x hx
  refine ⟨ν,testLifts_of_local ?_⟩
  intro r hr
  obtain ⟨V,s,hv⟩ := t r hr
  exact local_of_bundle ν hr V (ci_zero ν s) hv

end Vieta

namespace Geometry
open Level Frames FrameEquivalence Bundle
abbrev Gr (r : ℕ) := Plane ℂ r ⊤
abbrev VB (B : Type) [TopologicalSpace B] := JointTopology.VBundle ℂ B

variable {r : ℕ}

open Specs.Geo0702.Core.Principal
def Associated (W : VB (Gr r)) : Prop :=
  ∃ P : PrincipalBundle (isometryGroup ℂ r) (Gr r) (Stiefel ℂ r ⊤),
    P.proj = spanMap ∧ P.action.act = Grass.right ∧
    ∃ m : W.Metric, Nonempty (Link (isometryGroup ℂ r).subtype P W (some m))

structure Model (r : ℕ) where
  W : VB (Gr r)
  rank : W.rank = r
  metric : W.Metric
  associated : Associated W
  iso : ∀ q : Gr r, q.space ≃ₗ[ℂ] W.E q
  homeo : Total r ≃ₜ W.Total
  eq : ∀ q v, homeo ⟨q,v⟩ = ⟨q,iso q v⟩

lemma existsModel (hr : 0 < r) : Nonempty (Model r) := by
  obtain ⟨P,p,a,_,_⟩ := Models.models.{0}.2.2.2.2.2.2.1 ℂ r hr
  have corr := ((frameEquivalence ℂ).1 r).2
  obtain ⟨W,m,hm,⟨L⟩⟩ := corr.1 P
  cases m with
  | none => contradiction
  | some m =>
    obtain ⟨e,he⟩ := Charts.associated P p a
    obtain ⟨f,hf⟩ := (corr.2 hm L).1
    let t := e.symm.trans f
    have h (q : Gr r) : ∃ i : q.space ≃ₗ[ℂ] W.E q, ∀ v, t ⟨q,v⟩ = ⟨q,i v⟩ := by
      obtain ⟨u,rfl⟩ := Charts.span_surjective q
      obtain ⟨i,hi,_⟩ := L.linear (spanMap u) u (by rw [p])
      refine ⟨(fiberEquiv u).symm.trans i,?_⟩
      intro v
      obtain ⟨w,rfl⟩ := (fiberEquiv u).surjective v
      change f (e.symm (evaluate (u,w))) = _
      rw [← he,e.symm_apply_apply,hf,hi,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    choose i hi using h
    exact ⟨⟨W,L.rank,m,⟨P,p,a,m,⟨L⟩⟩,i,t,hi⟩⟩

lemma base_cont (hr : 0 < r) : Continuous (Grass.Tautological.base : Total r → Gr r) := by
  apply continuous_coinduced_dom.mpr
  exact (Charts.quotient ℂ r hr).2.continuous.comp continuous_fst

def baseMap (A : Utower) (hr : 0 < r) : C(finitePart A r, Gr r) :=
  ⟨fun t => (project A r t).base,(base_cont hr).comp (project_cont A r)⟩

def taut (M : Model r) (A : Utower) (hr : 0 < r) : VB (finitePart A r) :=
  M.W.pullback (baseMap A hr)

def sectionVec (M : Model r) (A : Utower) (hr : 0 < r) (x : finitePart A r) :
    (taut M A hr).E x :=
  M.iso _ (project A r x).vector

lemma sectionCont (M : Model r) (A : Utower) (hr : 0 < r) :
    Continuous (fun x => (⟨x,sectionVec M A hr x⟩ : (taut M A hr).Total)) := by
  apply (inducing_pullbackTotalSpaceEmbedding M.W.F M.W.E (baseMap A hr)).continuous_iff.mpr
  refine continuous_id.prodMk ?_
  apply (M.homeo.continuous.comp (project_cont A r)).congr
  intro x
  exact M.eq _ _

lemma overlap_ne (M : Model r) (A : Utower) (hr : 0 < r)
    (x : (pieces A r).intersectionPair.space) :
    sectionVec M A hr ((pieces A r).toLeft.map x) ≠ 0 := by
  intro h
  apply overlap A r x
  exact congrArg Subtype.val ((M.iso _).injective (h.trans (map_zero _).symm))


open Characteristic ProjectiveFormula

private lemma zero_rep {X : TopCat.{0}} {n m : ℕ} (h : n = m) (v : H ℤ X n)
    (e : Rep (n := m) (h ▸ v) (fun _ => 0)) : v = 0 := by
  subst m
  exact rep_unique e ⟨0,map_zero _,by intro s; simp⟩

lemma top_zero (μ : Cups) {X : Type} [TopologicalSpace X] (V : VB X)
    (hr : 0 < V.rank) (s : ∀ x, V.E x)
    (hc : Continuous fun x => (⟨x,s x⟩ : V.Total)) (hn : ∀ x, s x ≠ 0) :
    ci μ V V.rank = 0 := by
  obtain ⟨e,_,h⟩ := Characteristic.topComplex μ V
  have hp : 0 < V.underlyingReal.rank := by omega
  obtain ⟨O⟩ := BOrientation.assembly V.underlyingReal
  obtain ⟨φ,_,he⟩ := h hp O
  have hz := ((EulerLaws.nonzero V.underlyingReal s hc hn ℤ).1 O hp).1
  have z := he 0 hz.symm
  have eq : chern μ V V.rank = 0 := by
    apply zero_rep e.symm
    convert z using 1
    funext σ
    exact (map_zero _).symm
  unfold ci
  rw [eq,map_zero]

lemma overlap_zero (μ : Cups) (M : Model r) (A : Utower) (hr : 0 < r) :
    ci μ ((taut M A hr).pullback (pieces A r).toLeft.map.hom) r = 0 := by
  let V := taut M A hr
  let g := (pieces A r).toLeft.map.hom
  have h : (V.pullback g).rank = r := M.rank
  suffices ci μ (V.pullback g) (V.pullback g).rank = 0 by
    rw [h] at this
    exact this
  refine top_zero μ _ (h.symm ▸ hr) (fun x => sectionVec M A hr (g x)) ?_ (overlap_ne M A hr)
  exact (inducing_pullbackTotalSpaceEmbedding V.F V.E g).continuous_iff.mpr
    (continuous_id.prodMk ((sectionCont M A hr).comp g.continuous))


/-- In a bounded family of planes, frame coordinates are finite sums. -/
def Bounded (n : ℕ) (q : Gr r) := ∃ a : Frame ℂ r n, spanMap (extend le_top a) = q

lemma recover {n : ℕ} {q : Gr r} (hq : Bounded n q) (a : Stiefel ℂ r ⊤)
    (ha : spanMap a = q) (v : q.space) :
    a.eval (fun j => pairing (fun k : Fin n => columns a j k.val)
      (fun k => v.val k.val)) = v.val := by
  obtain ⟨b,rfl⟩ := hq
  obtain ⟨g,rfl⟩ := Charts.same_span _ _ ha.symm
  let c := Grass.right b g
  have hv : v.val ∈ LinearMap.range c.eval := by
    change v.val ∈ (spanMap (Grass.right (extend le_top b) g)).space
    rw [Charts.span_right]
    exact v.property
  obtain ⟨w,hw⟩ := hv
  change c.eval (fun j => pairing (fun k : Fin n => c.eval (Pi.single j 1) k.val)
    (fun k => v.val k.val)) = v.val
  rw [← hw]
  simp only [finitePair,Charts.pairing_single]

variable {Z : Type} [TopologicalSpace Z]

lemma intoTotal (hr : 0 < r) (q : Z → Gr r) (v : ∀ z, (q z).space)
    (cq : Continuous q) (cv : Continuous fun z => (v z).val)
    {n : ℕ} (hn : ∀ z, Bounded n (q z)) :
    Continuous (fun z => (⟨q z,v z⟩ : Total r)) := by
  obtain ⟨P,p,_,_,_⟩ := Models.models.{0}.2.2.2.2.2.2.1 ℂ r hr
  apply localCont
  intro z
  obtain ⟨c,_,hc⟩ := P.covers (q z)
  let U := q ⁻¹' c.baseSet
  refine ⟨U,c.isOpen_baseSet.preimage cq,hc,?_⟩
  let b : U → c.baseSet := fun y => ⟨q y.val,y.property⟩
  let a : U → Stiefel ℂ r ⊤ := fun y => c.section (b y)
  have ca : Continuous a := section_cont (B := P) c b ((cq.comp continuous_subtype_val).subtype_mk _)
  have ha (y : U) : spanMap (a y) = q y.val := by rw [← p]; exact c.section_proj (b y)
  let w : U → Std ℂ r := fun y j => pairing (fun k : Fin n => columns (a y) j k.val)
    (fun k => (v y.val).val k.val)
  have cw : Continuous w := by
    refine continuous_pi fun j => continuous_finsetSum _ fun k _ => ?_
    exact (((continuous_apply k.val).comp ((continuous_apply j).comp
      (Charts.union_columns.comp ca))).star).mul ((continuous_apply k.val).comp
        (cv.comp continuous_subtype_val))
  have ce : Continuous (evaluate : Stiefel ℂ r ⊤ × Std ℂ r → Total r) := continuous_coinduced_rng
  apply (ce.comp (ca.prodMk cw)).congr
  intro y
  have ext {x y : Total r} (h : x.base = y.base) (e : x.vector.val = y.vector.val) :
      x = y := by
    cases x; cases y
    cases h
    congr 1
    exact Subtype.ext e
  exact ext (ha y) (recover (hn y.val) (a y) (ha y) (v y.val))

lemma outTotal : Continuous (fun t : Total r => t.vector.val) := by
  apply continuous_coinduced_dom.mpr
  refine continuous_pi fun k => ?_
  change Continuous fun z : Stiefel ℂ r ⊤ × Std ℂ r => z.1.eval z.2 k
  simp only [Charts.row_eval]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply k).comp ((continuous_apply j).comp
      (Charts.union_columns.comp continuous_fst))).mul ((continuous_apply j).comp continuous_snd)


section ProductRoots
variable {X Y : TopCat.{0}} {s : ℕ} {μ : Cups}

lemma rootPull {V : VB X} {a : Fin r → HStar ℤ X} (g : Y ⟶ X)
    (h : HasRoots μ V a) :
    HasRoots μ (V.pullback g.hom) (fun j => μ.pullback g (a j)) := by
  obtain ⟨hr,L,⟨l⟩,hl⟩ := h
  refine ⟨hr,fun i => (L i).pullback g.hom,⟨⟨l.rank,fun y => l.coord (g y),?_⟩⟩,?_⟩
  · intro i
    exact (inducing_pullbackTotalSpaceEmbedding (L i).F (L i).E g.hom).continuous_iff.mpr
      ((Pullback.continuous_proj V.F V.E g.hom).prodMk
       ((l.continuous i).comp (Pullback.continuous_lift V.F V.E g.hom)))
  · intro i
    rw [← ci_pullback μ (L i) g,hl]

lemma rootJoin {U V W : VB X} {a : Fin r → HStar ℤ X} {b : Fin s → HStar ℤ X}
    (h : HasRoots μ V a) (k : HasRoots μ W b) (hr : U.rank = r+s)
    (e : ∀ x, U.E x ≃ₗ[ℂ] V.E x × W.E x)
    (c : Continuous fun z : U.Total => (⟨z.1,(e z.1 z.2).1⟩ : V.Total))
    (d : Continuous fun z : U.Total => (⟨z.1,(e z.1 z.2).2⟩ : W.Total)) :
    HasRoots μ U (Fin.append a b) := by
  obtain ⟨i,L,⟨l⟩,hl⟩ := h
  obtain ⟨j,N,⟨n⟩,hn⟩ := k
  subst r s
  let M : Fin V.rank ⊕ Fin W.rank → VB X := Sum.elim L N
  let t : Fin V.rank ⊕ Fin W.rank ≃ Fin U.rank :=
    finSumFinEquiv.trans (finCongr hr.symm)
  let q (x : X) : U.E x ≃ₗ[ℂ] (∀ i, (M i).E x) :=
    (e x).trans (((l.coord x).prodCongr (n.coord x)).trans
      (LinearEquiv.sumPiEquivProdPi ℂ _ _ (fun i => (M i).E x)).symm)
  have rank : ∀ i, (M i).rank = 1 := Sum.rec l.rank n.rank
  have cont : ∀ i, Continuous fun z : U.Total => (⟨z.1,q z.1 z.2 i⟩ : (M i).Total) := by
    rintro (i|i)
    · exact (l.continuous i).comp c
    · exact (n.continuous i).comp d
  refine ⟨hr,fun i => M (t.symm i),⟨⟨fun _ => rank _,fun x => (q x).trans
    (LinearEquiv.piCongrLeft' ℂ (fun i => (M i).E x) t),fun _ => cont _⟩⟩,?_⟩
  intro i
  change ci μ (M (finSumFinEquiv.symm (Fin.cast hr i))) 1 = _
  cases Fin.cast hr i using Fin.addCases with
  | left j =>
    rw [finSumFinEquiv_symm_apply_castAdd,Fin.append_left]
    exact hl j
  | right j =>
    rw [finSumFinEquiv_symm_apply_natAdd,Fin.append_right]
    exact hn j
end ProductRoots


section Realize
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Realization (V : VB X) (q : X → Gr r) where
  iso : ∀ x, V.E x ≃ₗ[ℂ] (q x).space
  out : Continuous fun z : V.Total => (⟨q z.1,iso z.1 z.2⟩ : Total r)
  into : ∀ {D : Type} [TopologicalSpace D] (p : D → X) (v : ∀ z, V.E (p z)),
    Continuous p → (Continuous fun z => (⟨q (p z),iso (p z) (v z)⟩ : Total r)) →
    Continuous (fun z => (⟨p z,v z⟩ : V.Total))

def Model.real (M : Model r) : Realization M.W id where
  iso x := (M.iso x).symm
  out := by
    apply M.homeo.symm.continuous.congr
    rintro ⟨x,v⟩
    apply M.homeo.symm_apply_eq.mpr
    simp only [M.eq,id_eq,LinearEquiv.apply_symm_apply]
  into := by
    intro D _ p v _ h
    apply (M.homeo.continuous.comp h).congr
    intro z
    simp only [Function.comp_apply,id_eq,M.eq,LinearEquiv.apply_symm_apply]

variable {V : VB X} {q : X → Gr r}
def Realization.pull (e : Realization V q) (g : C(Y,X)) :
    Realization (V.pullback g) (fun y => q (g y)) where
  iso y := e.iso (g y)
  out := e.out.comp (Pullback.continuous_lift V.F V.E g)
  into := by
    intro D _ p v hp hv
    exact (inducing_pullbackTotalSpaceEmbedding V.F V.E g).continuous_iff.mpr
      (hp.prodMk (e.into (g ∘ p) v (g.continuous.comp hp) hv))

lemma Realization.read (e : Realization V q) :
    Continuous fun z : V.Total => (e.iso z.1 z.2).val :=
  outTotal.comp e.out

lemma Realization.write (e : Realization V q) (hr : 0 < r)
    {n : ℕ} (h : ∀ x, Bounded n (q x)) (cq : Continuous q)
    (p : Y → X) (v : ∀ z, V.E (p z)) (cp : Continuous p)
    (cv : Continuous fun z => (e.iso (p z) (v z)).val) :
    Continuous fun z => (⟨p z,v z⟩ : V.Total) :=
  e.into p v cp (intoTotal hr _ _ (cq.comp cp) cv (fun z => h (p z)))

end Realize


section Families
variable {s : ℕ} {X Y : TopCat.{0}} {μ : Cups} {x : H ℤ limitSpace 2}
  {c : RankOneSpec.Coordinate A R} {a : Fin r → HStar ℤ X} {f : X ⟶ T A r}
  {b : Fin s → HStar ℤ Y} {g : Y ⟶ T A s}

lemma positive (h : Split c μ x r X f a) : 0 < r := by
  induction h with
  | line => decide
  | join _ _ ih _ => exact Nat.add_pos_left ih _

def planes (h : Split c μ x r X f a) : C(X,Gr r) :=
  (baseMap A (positive h)).comp (factorSplit A r h).hom

lemma planes_rep (h : Split c μ x r X f a) (z : X) {n : ℕ} (u : Frame ℂ r n)
    (e : f z = A.rep u 0) : planes h z = spanMap (extend le_top u) :=
  congrArg Grass.Tautological.base (project_rep A r (factorSplit A r h z) u 0 e)

lemma finite_dual (c : RankOneSpec.Coordinate A R) (i : ℕ) (z : CPstage i) :
    Bounded (i+1+1) (c.dual (inclStage i z)) := by
  obtain ⟨q,hq⟩ := (Schubert.stage_iff (c.dual (inclStage i z)) (i+1+1)).mpr (by
    intro v hv j hj
    have h : star v ∈ (inclStage i z).space := by
      apply (c.conjugate _ _).mpr
      change star (star v) ∈ _
      rwa [star_star]
    have hz := Schubert.finite_supported (show Plane ℂ 1 ↑(i+1+1 : ℕ) from z) h j hj
    simpa using hz)
  obtain ⟨u,rfl⟩ := Charts.span_surjective q
  exact ⟨u,hq⟩

lemma line_planes (c : RankOneSpec.Coordinate A R) (i : ℕ) (z : CPstage i) :
    planes (Split.line (c := c) (μ := μ) (x := x) i) z = c.dual (inclStage i z) := by
  obtain ⟨u,hu⟩ := finite_dual c i z
  refine (planes_rep (Split.line (c := c) (μ := μ) (x := x) i) z u ?_).trans hu
  change c.zero (c.dual (inclStage i z)) = _
  rw [← hu]
  exact c.section_eq _ u

def AtStage (f : X ⟶ T A r) (n : ℕ) : Prop := ∀ z, ∃ u : Frame ℂ r n, f z = A.rep u 0

lemma uniformStage (h : Split c μ x r X f a) : ∃ n, AtStage f n := by
  induction h with
  | line i =>
    refine ⟨i+1+1,fun z => ?_⟩
    obtain ⟨u,hu⟩ := finite_dual c i z
    refine ⟨u,?_⟩
    change c.zero (c.dual (inclStage i z)) = _
    rw [← hu]
    exact c.section_eq _ u
  | @join r s X Y _ _ _ _ f g a b left right ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    obtain ⟨L,i,prod⟩ := R.product r s n m
    refine ⟨L,fun z => ?_⟩
    obtain ⟨u,hu⟩ := hn z.1
    obtain ⟨v,hv⟩ := hm z.2
    obtain ⟨w,_,hw⟩ := prod u v
    refine ⟨w,?_⟩
    change R.mul r s (f z.1) (g z.2) = _
    rw [hu,hv,hw]
    apply congrArg (A.rep w)
    funext j
    cases j using Fin.addCases <;> simp

lemma bounded_planes (h : Split c μ x r X f a) {n : ℕ} (hn : AtStage f n) (z : X) :
    Bounded n (planes h z) := by
  obtain ⟨u,hu⟩ := hn z
  exact ⟨u,(planes_rep h z u hu).symm⟩

end Families


section Ambient
variable {X : Type} [TopologicalSpace X] {V : VB X} {q : X → Gr r}

/-- A bounded family of planes has the subspace topology on the fibers
also for continuous families of vectors over a varying point of the base. -/
lemma ambient (e : Realization V q) (hr : 0 < r) (cq : Continuous q)
    {n : ℕ} (hn : ∀ x, Bounded n (q x)) :
    ∃ u : ∀ z, V.E z →ₗ[ℂ] (ℕ → ℂ),
      (∀ z, Function.Injective (u z)) ∧ (∀ z, LinearMap.range (u z) = (q z).space) ∧
      ∀ (D : Type) [TopologicalSpace D] (p : D → X), Continuous p →
        ∀ t : ∀ d, V.E (p d), Continuous (fun d => (⟨p d,t d⟩ : V.Total)) ↔
          Continuous (fun d => u (p d) (t d)) := by
  refine ⟨fun z => (q z).space.subtype.comp (e.iso z).toLinearMap,
    fun z => Subtype.val_injective.comp (e.iso z).injective,?_,?_⟩
  · intro z
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact (e.iso z v).property
    · intro w hw
      obtain ⟨v,hv⟩ := (e.iso z).surjective ⟨w,hw⟩
      exact ⟨v,congrArg Subtype.val hv⟩
  · intro D _ p cp t
    exact ⟨fun h => e.read.comp h,e.write hr hn cq p t cp⟩

lemma oneRoot (μ : Cups) (V : VB X) (h : V.rank = 1)
    (a : Fin 1 → HStar ℤ (TopCat.of X)) (ha : ∀ j, ci μ V 1 = a j) :
    HasRoots μ V a := by
  let : Unique (Fin V.rank) := by rw [h]; infer_instance
  exact ⟨h,fun _ => V,⟨⟨fun _ => h,fun z => (LinearEquiv.funUnique (Fin V.rank) ℂ
    (V.E z)).symm,fun _ => continuous_id⟩⟩,fun _ => ha _⟩

end Ambient

section SplitBundles
variable {s : ℕ} {X Y : TopCat.{0}} {μ : Cups} {x : H ℤ limitSpace 2}
  {c : RankOneSpec.Coordinate A R} {a : Fin r → HStar ℤ X} {f : X ⟶ T A r}
  {b : Fin s → HStar ℤ Y} {g : Y ⟶ T A s}

def splitBundle (h : Split c μ x r X f a) (M : Model r) : VB X :=
  (taut M A (positive h)).pullback (factorSplit A r h).hom

def splitReal (h : Split c μ x r X f a) (M : Model r) :
    Realization (splitBundle h M) (planes h) :=
  (M.real.pull (baseMap A (positive h))).pull (factorSplit A r h).hom

lemma lineRoot (hx : Positive x) (i : ℕ) (M : Model 1) :
    HasRoots μ (splitBundle (Split.line (c := c) (μ := μ) (x := x) i) M)
      (firstRoot μ x i) := by
  let h := Split.line (c := c) (μ := μ) (x := x) i
  have hb (z : CPstage i) : Bounded (i+1+1) (stage (i+1) z) := by
    obtain ⟨u,hu⟩ := Charts.span_surjective (show Plane ℂ 1 ↑(i+1+1 : ℕ) from z)
    exact ⟨u,congrArg (extendPlane le_top) hu⟩
  obtain ⟨u,hu,ru,cu⟩ := ambient (M.real.pull (stage (i+1))) (by decide)
    (stage (i+1)).continuous hb
  obtain ⟨n,hn⟩ := uniformStage h
  obtain ⟨v,hv,rv,cv⟩ := ambient (splitReal h M) (positive h) (planes h).continuous
    (bounded_planes h hn)
  have conj (z : CPstage i) (w : ℕ → ℂ) :
      w ∈ z.space ↔ (fun j => star (w j)) ∈ LinearMap.range (v z) := by
    rw [rv,line_planes]
    exact c.conjugate (inclStage i z) w
  have he := ThomHomologyLineSign.first μ x hx (i+1) M.W M.associated M.rank
    (splitBundle h M) M.rank u v hu hv ru conj cu cv
  apply oneRoot μ (splitBundle h M) M.rank
  intro j
  exact (congrArg (DirectSum.of _ 2) he).trans
    (μ.pullback_homogeneous (inclStage i) 2 x).symm


/-- Block multiplication of zero sections gives the ordered direct sum on
the finite product. The two ambient bounds are fixed before choosing the
embedding of the combined coordinates. -/
lemma blockRoots [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (h : Split c μ x r X f a) (k : Split c μ x s Y g b)
    (D : Model r) (E : Model s) (M : Model (r+s))
    (ha : HasRoots μ (splitBundle h D) a) (hb : HasRoots μ (splitBundle k E) b) :
    HasRoots μ (splitBundle (h.join k) M) (roots μ a b) := by
  let p := firstProjection X Y
  let q := secondProjection X Y
  let U := splitBundle (h.join k) M
  let V := (splitBundle h D).pullback p.hom
  let W := (splitBundle k E).pullback q.hom
  obtain ⟨n,hn⟩ := uniformStage h
  obtain ⟨m,hm⟩ := uniformStage k
  obtain ⟨o,ho⟩ := uniformStage (h.join k)
  obtain ⟨u,hu,ru,cu⟩ := ambient (splitReal (h.join k) M) (positive (h.join k))
    (planes (h.join k)).continuous (bounded_planes (h.join k) ho)
  obtain ⟨v,hv,rv,cv⟩ := ambient ((splitReal h D).pull p.hom) (positive h)
    ((planes h).continuous.comp p.hom.continuous) (fun z => bounded_planes h hn (p z))
  obtain ⟨w,hw,rw',cw⟩ := ambient ((splitReal k E).pull q.hom) (positive k)
    ((planes k).continuous.comp q.hom.continuous) (fun z => bounded_planes k hm (q z))
  obtain ⟨L,i,prod⟩ := R.product r s n m
  have frames (z : productSpace X Y) :
      ∃ (a : Frame ℂ r n) (b : Frame ℂ s m) (c : Frame ℂ (r+s) L),
        joined i a b c ∧ LinearMap.range (u z) = LinearMap.range c.eval ∧
          LinearMap.range (v z) = LinearMap.range a.eval ∧
          LinearMap.range (w z) = LinearMap.range b.eval := by
    obtain ⟨α,hα⟩ := hn (p z)
    obtain ⟨β,hβ⟩ := hm (q z)
    obtain ⟨γ,hγ,he⟩ := prod α β
    have hz : blockMap R f g z = A.rep γ 0 := by
      change R.mul r s (f (p z)) (g (q z)) = _
      rw [hα,hβ,he]
      apply congrArg (A.rep γ)
      funext j
      cases j using Fin.addCases <;> simp
    exact ⟨α,β,γ,hγ,
      (ru z).trans (congrArg Plane.space (planes_rep (h.join k) z γ hz)),
      (rv z).trans (congrArg Plane.space (planes_rep h (p z) α hα)),
      (rw' z).trans (congrArg Plane.space (planes_rep k (q z) β hβ))⟩
  obtain ⟨e,h₁,h₂⟩ := ThomHomologyFrameBlocks.split U V W u v w hu hv hw cu cv cw
    (r := r) (s := s) (N := n) (M := m) i frames
  exact rootJoin (U := U) (rootPull p ha) (rootPull q hb) M.rank e h₁ h₂

lemma splitRoots (hx : Positive x) (h : Split c μ x r X f a) :
    ∀ M : Model r, HasRoots μ (splitBundle h M) a := by
  induction h with
  | line i => exact lineRoot (c := c) hx i
  | join h k ih ik =>
    intro M
    obtain ⟨D⟩ := existsModel (positive h)
    obtain ⟨E⟩ := existsModel (positive k)
    exact blockRoots h k D E M (ih D) (ik E)

end SplitBundles
end Geometry

theorem calculation : ThomHomologySpec.calculation := by
  apply calculation_of_lifts
  intro A R _ _ _ _ c x hx
  obtain ⟨μ⟩ := Chern.integral.1
  refine ⟨μ,testLifts_of_local ?_⟩
  intro r hr
  obtain ⟨M⟩ := Geometry.existsModel hr
  exact local_of_bundle μ hr (Geometry.taut M A hr) (Geometry.overlap_zero μ M A hr)
    (fun _ _ _ h => Geometry.splitRoots hx h M)

section Stabilization

/-- Relabelling by equality of ranks is transport, with no block permutation. -/
lemma push_rank_congr (R : ThomRingSpec.Ring A) {r s n : ℕ} (h : r = s) (y : HZ (T A r) n) :
    HEq (pushZ (TopCat.ofHom (R.act (finCongr h)).hom) y) y := by
  subst s
  have eq : TopCat.ofHom (R.act (finCongr (rfl : r = r))).hom = 𝟙 (T A r) := by
    rw [finCongr_refl]
    ext x
    exact R.id r x
  apply heq_of_eq
  unfold pushZ
  rw [eq]
  exact ConcreteCategory.congr_hom ((homologyFunctor ℤ ℤ (n : ℤ)).map_id (T A r)) y

private lemma linearRegrade {V : Type} [AddCommGroup V] [Module ℤ V]
    {X : TopCat.{0}} {n m : ℕ} (e : n = m) (f : V →ₗ[ℤ] HZ X n) :
    ∃ g : V →ₗ[ℤ] HZ X m, ∀ v, HEq (f v) (g v) := by
  subst m
  exact ⟨f,fun _ => HEq.rfl⟩

abbrev unitMap (R : ThomRingSpec.Ring A) (e : LineSpaces.CP ≃ₜ Sphere) :
    ThomHomologySpec.Plane ⟶ T A 1 :=
  TopCat.ofHom ((R.η 1).hom.comp (⟨e,e.continuous⟩ : C(LineSpaces.CP,Sphere)))

/-- The double suspension followed by the structure map agrees with
left multiplication by the image of the sphere class, on every class. -/
theorem transition_product (R : ThomRingSpec.Ring A) (d : StructureMaps A)
    (hd : RankOneSpec.Stage A R d) (e : LineSpaces.CP ≃ₜ Sphere)
    (g : HZ ThomHomologySpec.Plane 2) (r k : ℕ) :
    ∃ f : B A r k →ₗ[ℤ] B A (r+1) k, transition A d e g r k f ∧
      ∀ y z, Product A R 1 r 0 k (pushZ (unitMap R e) g) y z → HEq (f y) z := by
  obtain ⟨q,hq,hL,hqmul⟩ := ThomHomologySuspension.collapse A R d hd e r
  let F := homologyFunctor ℤ ℤ ((2 + deg r k : ℕ) : ℤ)
  let W := (suspension (suspension (A.level r))).space
  let D : W ⟶ T A (r+1) := TopCat.ofHom (d r).hom
  let Q : productSpace ThomHomologySpec.Plane (T A r) ⟶ W := TopCat.ofHom q
  let C := (homologyCross ℤ ThomHomologySpec.Plane (T A r) 2 (deg r k)).comp
    (TensorProduct.mk ℤ (HZ ThomHomologySpec.Plane 2) (B A r k) g)
  let u : B A r k →ₗ[ℤ] HZ (T A (r+1)) (2 + deg r k) :=
    (F.map D).hom.comp ((F.map Q).hom.comp C)
  obtain ⟨f,hf⟩ := linearRegrade (X := T A (r+1)) (n := 2 + deg r k)
    (m := deg (r+1) k) (by unfold deg; omega) u
  refine ⟨f,⟨q,hq,hf⟩,?_⟩
  intro y z h
  let L : productSpace ThomHomologySpec.Plane (T A r) ⟶
      (Spaces.product (A.level 1) (A.level r)).space :=
    @TopCat.ofHom (productSpace ThomHomologySpec.Plane (T A r))
      (Spaces.product (A.level 1) (A.level r)).space _ _
      ⟨fun p => (R.η 1 (e p.1),p.2),hL⟩
  let j : T A (1+r) ⟶ T A (r+1) := TopCat.ofHom (R.act (finCongr (Nat.add_comm 1 r))).hom
  have comm : Q ≫ D = (L ≫ blockMorphism R 1 r) ≫ j := by
    ext p
    exact hqmul p.1 p.2
  have hy : pushZ (𝟙 (T A r)) y = y := by
    unfold pushZ
    rw [CategoryTheory.Functor.map_id,ModuleCat.id_apply]
  have hp := block_push_of_lift (r := 1) (s := r) (k := 0) (l := k)
    R (unitMap R e) (𝟙 (T A r)) L rfl g y z (by rw [hy]; exact h)
  let v := crossZ (X := ThomHomologySpec.Plane) (Y := T A r) (n := 2) (m := deg r k) g y
  have eq : F.map D (F.map Q v) = F.map j (F.map (L ≫ blockMorphism R 1 r) v) := by
    rw [← ConcreteCategory.comp_apply,← F.map_comp,comm,F.map_comp,
      ConcreteCategory.comp_apply]
  exact (hf y).symm.trans ((heq_of_eq eq).trans
    ((push_rank_congr R (Nat.add_comm 1 r)
      (pushZ (L ≫ blockMorphism R 1 r) v)).trans hp))

private lemma transportBasis (b : Tables A) {r s k l : ℕ} (er : r = s) (ek : k = l)
    (hr : 0 < r) (hs : 0 < s) (a : ThomHomologySpec.Mono r k) :
    ∃ t : ThomHomologySpec.Mono s l, t.val = a.val ∧ HEq (b r k hr a) (b s l hs t) := by
  subst s
  subst l
  exact ⟨a,rfl,HEq.rfl⟩

/-- Exponents are unchanged by the actual transition, including at ranks
too small to contain every word of this weight. -/
theorem transition_basis (b : Tables A) (hb : blocks A R b)
    {c : RankOneSpec.Coordinate A R} {e : LineSpaces.CP ≃ₜ Sphere}
    {g : HZ ThomHomologySpec.Plane 2} (h : fiberClass A R c b e g)
    (d : StructureMaps A) (hd : RankOneSpec.Stage A R d) (r k : ℕ) (hr : 0 < r) :
    ∃ f : B A r k →ₗ[ℤ] B A (r+1) k, transition A d e g r k f ∧
      ∀ a : ThomHomologySpec.Mono r k, ∃ t : ThomHomologySpec.Mono (r+1) k, t.val = a.val ∧
        f (b r k hr a) = b (r+1) k (Nat.succ_pos r) t := by
  obtain ⟨f,hf,hprod⟩ := transition_product R d hd e g r k
  obtain ⟨a₀,ha₀,he⟩ := h.2.2.2
  have unit : pushZ (unitMap R e) g = b 1 0 (by decide) a₀ := he
  refine ⟨f,hf,?_⟩
  intro a
  obtain ⟨w,hw,hp⟩ := hb 1 r 0 k (by decide) hr a₀ a
  obtain ⟨t,ht,htb⟩ := transportBasis b (Nat.add_comm 1 r) (Nat.zero_add k)
    (Nat.add_pos_left (by decide) r) (Nat.succ_pos r) w
  rw [ha₀,zero_add a.val] at hw
  refine ⟨t,ht.trans hw,?_⟩
  rw [unit] at hprod
  exact eq_of_heq ((hprod _ _ hp).trans htb)

/-- Send a monomial in the rank-bounded basis to its polynomial word. -/
def wordMap (b : Tables A) (r k : ℕ) (hr : 0 < r) :
    B A r k →ₗ[ℤ] (Word k →₀ ℤ) :=
  (b r k hr).constr ℤ fun a => Finsupp.single ⟨a.val,a.property.1⟩ 1

lemma wordMap_basis (b : Tables A) (r k : ℕ) (hr : 0 < r) (a : ThomHomologySpec.Mono r k) :
    wordMap b r k hr (b r k hr a) = Finsupp.single ⟨a.val,a.property.1⟩ 1 := by
  rw [wordMap,Module.Basis.constr_basis]

lemma wordMap_bijective (b : Tables A) (r k : ℕ) (hr : 0 < r) (hk : k ≤ r) :
    Function.Bijective (wordMap b r k hr) := by
  let w := (b r k hr).reindex (forgetLength hk)
  have eq : wordMap b r k hr = w.repr.toLinearMap := by
    apply (b r k hr).ext
    intro a
    change wordMap b r k hr (b r k hr a) = w.repr (b r k hr a)
    have ha : w (forgetLength hk a) = b r k hr a := by
      unfold w
      rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    rw [wordMap_basis,← ha,Module.Basis.repr_self]
    rfl
  rw [eq]
  exact w.repr.bijective

theorem polynomialPresentation (b : Tables A) (hb : blocks A R b)
    {c : RankOneSpec.Coordinate A R} {e : LineSpaces.CP ≃ₜ Sphere}
    {g : HZ ThomHomologySpec.Plane 2} (h : fiberClass A R c b e g)
    (d : StructureMaps A) (hd : RankOneSpec.Stage A R d) :
    presentation A R b d e g := by
  refine ⟨wordMap b,wordMap_basis b,wordMap_bijective b,?_,?_⟩
  · intro r k hr
    obtain ⟨f,hf,ha⟩ := transition_basis b hb h d hd r k hr
    refine ⟨f,hf,ha,?_⟩
    have eq : (wordMap b (r+1) k (Nat.succ_pos r)).comp f = wordMap b r k hr := by
      apply (b r k hr).ext
      intro a
      obtain ⟨t,ht,htb⟩ := ha a
      rw [LinearMap.comp_apply,htb,wordMap_basis,wordMap_basis]
      exact congrArg (fun w : Word k => Finsupp.single w (1 : ℤ)) (Subtype.ext ht)
    exact fun y => DFunLike.congr_fun eq y
  · intro r s k l hr hs a v
    obtain ⟨t,ht,hp⟩ := hb r s k l hr hs a v
    exact ⟨⟨t.val,t.property.1⟩,_,ht,hp,wordMap_basis b _ _ _ t⟩

end Stabilization

theorem spectrum : ThomHomologySpec.spectrum := by
  intro A R _ _ _ _ c x b hx gen hb d hd
  obtain ⟨e,g,h⟩ := ThomHomologyUnitFiber.normalization A R c x b hx gen
  exact ⟨e,g,h,polynomialPresentation b hb h d hd⟩

end IndexGeometry.TOP05.ThomHomology
