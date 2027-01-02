import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryRelations
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_A1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerRemoval
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixRealize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SingleCrossing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.WindowToHandles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MarkedSlides
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MarkedStabilization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BeltSignComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.IsolatedReattachment

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace IndexGeometry.TOP08.TwoLevel
open IndexGeometry.TOP08.Geometry JointTopology HandleData SurgeryData JointTopology.Homotopy P202Specs.Topology
open JointTopology.Surgery.Whitehead TwoLevelSpec
open JointTopology.Surgery.SDeckAction.Spec BandSpec

theorem ordered : TwoLevelSpec.ordered := by
  intro B D hd
  have h : 6 ≤ D.val.W.dim := by rw [D.val.incoming.dim]; omega
  refine ⟨LayerRemoval.Marking.ofMarked D.val,?_,rfl,rfl,rfl,HEq.rfl,HEq.rfl,
    LayerRemoval.Marking.twoMarked D.val h D.property⟩
  exact inferInstanceAs (IsEmpty (ULift.{0} Empty))

theorem realization : TwoLevelSpec.realization := MatrixRealize.result

variable {B : IncomingManifold} {D : HCobordism B} {x : B.M}

theorem permute {X Y : Stage (Pi1 B.M x)} (h : exhibits D x X false)
    (σ τ : Fin Y.1 ≃ Fin X.1)
    (e : ∀ i j, Y.2.val i j = X.2.val (σ i) (τ j)) : exhibits D x Y false := by
  obtain ⟨L,N,C,T,a,b,f,sa,sb,sf,l,r,_,sc,reg,i,g,hi,bi,hg,lo,up,seq,c,u,z,w,
    gen,lc,uc,eq⟩ := h
  refine ⟨L,N,C,T,a,b,f,sa,sb,sf,l,r,by simp,sc,reg,i,g,hi,bi,hg,
    τ.trans lo,σ.trans up,seq,c ∘ τ,u ∘ σ,z ∘ τ,w ∘ σ,
    fun j => ⟨(gen _).1,(gen _).2⟩,fun j => lc _,fun j => uc _,?_⟩
  dsimp only [Function.comp_apply] at eq ⊢
  intro j
  rw [eq (σ j), ← Equiv.sum_comp τ]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.map_apply, e]

theorem permuteLeft {X : Stage (Pi1 B.M x)} (h : exhibits D x X false)
    (σ : Equiv.Perm (Fin X.1)) :
    exhibits D x ⟨X.1,permutation _ σ * X.2⟩ false := by
  refine permute h σ.symm (Equiv.refl _) ?_
  intro i j
  exact congrArg (fun M => M i j) (PEquiv.toMatrix_toPEquiv_mul σ.symm X.2.val)

theorem permuteRight {X : Stage (Pi1 B.M x)} (h : exhibits D x X false)
    (σ : Equiv.Perm (Fin X.1)) :
    exhibits D x ⟨X.1,X.2 * permutation _ σ⟩ false := by
  refine permute h (Equiv.refl _) σ ?_
  intro i j
  exact congrArg (fun M => M i j) (PEquiv.mul_toMatrix_toPEquiv X.2.val σ.symm)


theorem cancelZero (hd : 5 ≤ B.M.dim) (h : exhibits D x ⟨0,1⟩ false) :
    exhibits D x ⟨0,1⟩ true := by
  obtain ⟨L,N,C,T,a,b,f,sa,sb,sf,l,r,_,sc,reg,i,g,hi,bi,hg,inc⟩ := h
  refine ⟨L,N,C,T,a,b,f,sa,sb,sf,l,r,fun _ => ?_,sc,reg,i,g,hi,bi,hg,inc⟩
  obtain ⟨lo,up,_⟩ := inc
  have : IsEmpty (ReorderData.Index T.lower) :=
    ⟨fun j => Fin.elim0 (lo.symm ⟨_, List.get_mem T.lower.marks j⟩)⟩
  have : IsEmpty (ReorderData.Index T.upper) := by
    exact ⟨fun j => Fin.elim0 (up.symm ⟨((T.upper.marks.get j).1, T.upper.afterStrip ∘
      (T.upper.marks.get j).2), List.mem_map.mpr ⟨_,List.get_mem T.upper.marks j,rfl⟩⟩)⟩
  let m : ReorderData.Matching T.lower T.upper :=
    ⟨Equiv.equivOfIsEmpty _ _,fun j => isEmptyElim j,fun j => isEmptyElim j⟩
  obtain ⟨J,_⟩ := SingleCrossing.matched (by decide : 1 ≤ 2) (by omega : 2 < B.M.dim) T m
  exact ⟨⟨m⟩,⟨J⟩⟩

theorem realizesStage (B : IncomingManifold) (hd : 5 ≤ B.M.dim) (x : B.M)
    (X : Stage (Pi1 B.M x)) : ∃ D : HCobordism B, exhibits D x X false := by
  obtain ⟨D,L,N,C,T,a,b,f,sa,sb,sf,l,r,h⟩ :=
    MatrixRealize.result B hd x X.1 X.2.val X.2.isUnit
  exact ⟨D,L,N,C,T,a,b,f,sa,sb,sf,l,r,by simp,h⟩

open KTheoryFoundations

/-- Separate the remaining geometric moves from finite composition. -/
theorem changesOfGenerators
    (signed : ∀ (X : Stage (Pi1 B.M x)), exhibits D x X false → ∀ i a,
      let U := WhiteheadGroup.signedBasisChange (Pi1 B.M x) i a (n := X.1)
      exhibits D x ⟨X.1,U * X.2⟩ false ∧ exhibits D x ⟨X.1,X.2 * U⟩ false)
    (slide : ∀ (X : Stage (Pi1 B.M x)), exhibits D x X false →
      ∀ (i j : Fin X.1) (ne : i ≠ j) (a : RingOf (Pi1 B.M x)),
      let U := finiteTransvection i j ne a
      exhibits D x ⟨X.1,U * X.2⟩ false ∧ exhibits D x ⟨X.1,X.2 * U⟩ false)
    (birth : ∀ (X : Stage (Pi1 B.M x)), exhibits D x X false →
      ∀ (m : ℕ) (le : X.1 ≤ m), exhibits D x ⟨m,blockGL le X.2⟩ false)
    {X Y : Stage (Pi1 B.M x)} (start : exhibits D x X false)
    (path : reduction X Y) : exhibits D x Y false := by
  induction path with
  | refl => exact start
  | @tail Z Y _ step ih =>
    rcases step with ⟨U,gen,e⟩ | ⟨m,le,rfl⟩
    · have both : exhibits D x ⟨Z.1,U * Z.2⟩ false ∧ exhibits D x ⟨Z.1,Z.2 * U⟩ false := by
        rcases gen with ⟨i,a,rfl⟩ | ⟨σ,rfl⟩ | ⟨i,j,ne,a,rfl⟩
        · exact signed Z ih i a
        · exact ⟨permuteLeft ih σ,permuteRight ih σ⟩
        · exact slide Z ih i j ne a
      rcases e with rfl | rfl
      · exact both.1
      · exact both.2
    · exact birth Z ih m le


/-- It suffices to construct slides by single signed deck elements on each side. -/
theorem slidesOfBands {n : ℕ} (i j : Fin n) (ne : i ≠ j)
    (band : ∀ A : FiniteGL (RingOf (Pi1 B.M x)) n, exhibits D x ⟨n,A⟩ false →
      ∀ (g : Pi1 B.M x) (s : ℤˣ),
      let U := finiteTransvection i j ne (MonoidAlgebra.single g s.val)
      exhibits D x ⟨n,U * A⟩ false ∧ exhibits D x ⟨n,A * U⟩ false)
    (A : FiniteGL (RingOf (Pi1 B.M x)) n) (h : exhibits D x ⟨n,A⟩ false)
    (a : RingOf (Pi1 B.M x)) :
    let U := finiteTransvection i j ne a
    exhibits D x ⟨n,U * A⟩ false ∧ exhibits D x ⟨n,A * U⟩ false := by
  obtain ⟨l,rfl⟩ := Bands.expansion a
  induction l with
  | nil =>
    have zero : finiteTransvection i j ne (0 : RingOf (Pi1 B.M x)) = 1 := by
      apply Units.ext
      simp
    simpa only [List.map_nil,List.sum_nil,zero,one_mul,mul_one] using And.intro h h
  | cons gs l ih =>
    let b : RingOf (Pi1 B.M x) :=
      (l.map fun u => MonoidAlgebra.single u.1 u.2.val).sum
    let c : RingOf (Pi1 B.M x) := MonoidAlgebra.single gs.1 gs.2.val
    let t := finiteTransvection i j ne (R := RingOf (Pi1 B.M x))
    change exhibits D x ⟨n,t (c+b) * A⟩ false ∧ exhibits D x ⟨n,A * t (c+b)⟩ false
    constructor
    · rw [show t (c+b) = t c * t b from (finiteTransvection_add i j ne c b).symm,mul_assoc]
      exact (band _ ih.1 gs.1 gs.2).1
    · rw [add_comm c b,show t (b+c) = t b * t c from
        (finiteTransvection_add i j ne b c).symm,← mul_assoc]
      exact (band _ ih.2 gs.1 gs.2).2

section Sign
open CategoryTheory HomologicalComplex Set JointTopology.DiskCopies JointTopology.DiskSpec
open JointTopology.Incidence JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation

theorem oriented {M : Type} [AddCommGroup M] [Module ℤ M] (s : ℤˣ)
    {z : M} (h : IsGenerator ℤ z) : IsGenerator ℤ (s.val • z) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h
  · rw [Units.val_neg,Units.val_one,neg_one_zsmul]
    unfold IsGenerator
    simp only [smul_neg]
    exact (Equiv.neg M).bijective.comp h

theorem relift {Y E : Type} [TopologicalSpace E] (p : E → Y)
    {V A : Set Y} {k : ℕ} (c : diskPair k ⟶ liftedPair p V A)
    (z : H (diskPair k) k) (g : deckGroup p) (s : ℤˣ) :
    pushH k (c ≫ (pairAction p V A g).asHom) (s.val • z) =
    (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom
      (MonoidAlgebra.single g s.val) (pushH k c z) := by
  have e : pushH k (c ≫ (pairAction p V A g).asHom) z =
      (rep (action p (MonoidHom.id _) V A) k g) (pushH k c z) := by
    unfold pushH
    rw [Functor.map_comp]
    rfl
  rw [map_zsmul,e]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [Units.val_one,one_smul,Representation.asAlgebraHom_single_one]
  · rw [Units.val_neg,Units.val_one,neg_one_zsmul,MonoidAlgebra.single_neg,map_neg,
        Representation.asAlgebraHom_single_one]
    rfl

theorem changeIncidence {d n : ℕ} {L N : HandleData.Closed.{0} d}
    {C : Cobordism L N} (T : TwoLayer C 2) {E : Type} [TopologicalSpace E]
    [ConnectedSpace E] {p : E → C.W.X} (hp : regularCover p)
    {A B : MatrixRealize.Square (deckGroup p) n}
    (h : MatrixRealizeSpec.incidence T p A)
    (u v : Fin n → ℤˣ × deckGroup p)
    (eq : ∀ i j, MonoidAlgebra.single (u i).2 (u i).1.val * A i j =
      B i j * MonoidAlgebra.single (v j).2 (v j).1.val) :
    MatrixRealizeSpec.incidence T p B := by
  obtain ⟨lo,up,seq,c,f,z,w,gen,lc,uc,rows⟩ := h
  obtain ⟨_,_,seq',lin⟩ := Handles.stages T hp
  have same : seq' = seq := Subsingleton.elim _ _
  subst seq'
  refine ⟨lo,up,seq,fun j => c j ≫ (pairAction p _ _ (v j).2).asHom,
    fun i => f i ≫ (pairAction p _ _ (u i).2).asHom,
    fun j => (v j).1.val • z j,fun i => (u i).1.val • w i,
    fun i => ⟨oriented _ (gen i).1,oriented _ (gen i).2⟩,
    fun j y => ((v j).2.property _).trans (lc j y),
    fun i y => ((u i).2.property _).trans (uc i y),?_⟩
  dsimp only at rows ⊢
  intro i
  erw [relift (k := 3) p (f i) (w i) (u i).2 (u i).1,lin,rows,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  erw [relift (k := 2) p (c j) (z j) (v j).2 (v j).1,← Module.End.mul_apply,← map_mul,eq,map_mul]
  rfl

open JointTopology.LayerData

open private JointTopology.HAcyclic.rows from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_7

theorem matrixOfBases {G G' M N : Type} [Group G] [Group G']
    [AddCommGroup M] [AddCommGroup N] [Module (RingOf G') M] [Module (RingOf G') N]
    {n : ℕ} (a : Module.Basis (Fin n) (RingOf G') M)
    (b : Module.Basis (Fin n) (RingOf G') N) (e : G ≃* G') (f : M ≃ₗ[RingOf G'] N) :
    ∃ A : KTheoryFoundations.FiniteGL (RingOf G) n, ∀ i,
      f (a i) = ∑ j, MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom (A.val i j) • b j := by
  let σ := MonoidAlgebra.mapDomainRingEquiv ℤ e.symm
  let W := Matrix.of fun i j => σ (b.repr (f (a i)) j)
  obtain ⟨V,hv,vh⟩ := (JointTopology.HAcyclic.rows σ a b f).2.2 a b
  refine ⟨⟨W,V,hv,vh⟩,fun i => ?_⟩
  refine (b.sum_repr (f (a i))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun r : RingOf G' => r • b j)
    (σ.symm_apply_apply (b.repr (f (a i)) j)).symm

theorem coreBasis {Y E : Type} [TopologicalSpace E] (p : E → Y)
    {d k q n : ℕ} {L : HandleData.Closed.{0} d} {W X : Body (d+1)}
    {f : W.X → X.X} {ms : List (Mark L X k q)} {j : X.X → Y} {V : Set Y}
    (hc : OneLayer.calculation (W := W) p f ms j V)
    (e : Fin n ≃ {m // m ∈ ms}) :
    let Q := liftedPair p V (j '' range f)
    ∃ (c : Fin n → (diskPair k ⟶ Q)) (z : Fin n → H (diskPair k) k),
      (∀ i, IsGenerator ℤ (z i)) ∧
      (∀ i x, p ((c i).map x).val = j ((e i).val.2 (axis k q (OneLayer.coord k x)))) ∧
      ∃ m : Module (RingOf (deckGroup p)) (H Q k),
        letI := m
        (∀ (r : RingOf (deckGroup p)) (x : H Q k),
          r • x = (rep (action p (MonoidHom.id _) V (j '' range f)) k).asAlgebraHom r x) ∧
        ∃ b : Module.Basis (Fin n) (RingOf (deckGroup p)) (H Q k),
          ∀ i, b i = pushH k (c i) (z i) := by
  obtain ⟨_,⟨l,hl⟩,bases⟩ := hc
  obtain ⟨o,⟨_,ho⟩,_⟩ := DLinearSign.generators ℤ k (DiskSpec.E k)
    (ContinuousLinearEquiv.refl ℝ _) 1
  obtain ⟨z,c,hz,proj,m,hm,b,hb,_⟩ := (bases l hl).2 (fun _ => o) (fun _ => ho)
  refine ⟨c ∘ e,z ∘ e,fun i => (hz _).1,fun i x => ?_,m,hm,b.reindex e.symm,?_⟩
  · exact (congrArg p (proj (e i) x)).trans (congrFun (hl (e i)).2 _)
  · intro i
    rw [Module.Basis.reindex_apply,Equiv.symm_symm,hb]
    rfl

theorem basedMatrix {d : ℕ} {L N : HandleData.Closed.{0} d}
    {C : Cobordism L N} (T : TwoLayer C 2) (hc : ConnectedSpace C.W.X)
    (he : SurgeryData.IsHCobordism C) (y : C.W.X)
    [ConnectedSpace (HCover.Spec.Total y)]
    (hp : regularCover (SubgroupCover.endpoint (b := y) ⊥))
    {G : Type} [Group G] (e : G ≃* deckGroup (SubgroupCover.endpoint (b := y) ⊥))
    (bottom : (T.upper.old ∘ T.lower.afterStrip) '' range T.lower.beforeStrip =
      T.upper.old '' range T.lower.old) :
    ∃ A : KTheoryFoundations.FiniteGL (RingOf G) T.lower.marks.length,
      MatrixRealizeSpec.incidence T (SubgroupCover.endpoint (b := y) ⊥)
        (A.val.map (MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom)) := by
  classical
  let p : HCover.Spec.Total y → C.W.X := SubgroupCover.endpoint ⊥
  have nd {k q : ℕ} {M : HandleData.Closed.{0} d} {W : Body (d+1)}
      {ms : List (Mark M W k q)}
      (h : ms.Pairwise (fun a b => Disjoint (range a.2) (range b.2))) : ms.Nodup := by
    apply h.imp
    intro a b hab heq
    subst b
    let t := axis k q ⟨0,by simp⟩
    exact disjoint_left.mp hab (mem_range_self t) (mem_range_self t)
  obtain ⟨zero,size,_⟩ := HAcyclic.invertible T hc he y
  let lo := List.Nodup.getEquiv _ (nd (LayerRetract.batchMotion T.lower.handles).1.2.2)
  let up := (finCongr (show T.lower.marks.length = (blocks T.upper).length by
    simp [blocks,size])).trans (List.Nodup.getEquiv _
      (nd (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.2.2))
  obtain ⟨low,high,h,lin⟩ := Handles.stages T hp
  obtain ⟨c,z,hz,lc,m,hm,b,hb⟩ := coreBasis p low lo
  have upper := coreBasis p high up
  dsimp only at upper
  rw [Set.image_id] at upper
  obtain ⟨u,w,hw,uc,n,hn,a,ha⟩ := upper
  let V := range T.upper.old
  let A := (T.upper.old ∘ T.lower.afterStrip) '' range T.lower.beforeStrip
  have sub : A ⊆ V := by rintro _ ⟨x,_,rfl⟩; exact ⟨_,rfl⟩
  let S := liftedSequence p (range id) sub
  have z0 : ∀ i, Subsingleton (H (liftedPair p (range id) A) i) := by
    unfold A
    rw [bottom]
    exact zero
  let t := connecting h 3 2 (by decide)
  let q := pushH 2 (forgetOuter p A V)
  have it : IsIso t :=
    (shortExact_of_degreewise_shortExact S h).isIso_δ 3 2 (by decide)
      (ModuleCat.isZero_iff_subsingleton.mpr (z0 3))
      (ModuleCat.isZero_iff_subsingleton.mpr (z0 2))
  have iq : IsIso q :=
    ((relativeHomologyFunctor ℤ ℤ 2).mapIso (HandleBoundary.flatten p A V)).isIso_hom
  let δ := t ≫ q
  let : Module (RingOf (deckGroup p)) (H (liftedPair p V A) 2) := m
  let : Module (RingOf (deckGroup p)) (H (liftedPair p (range id) V) 3) := n
  let F : H (liftedPair p (range id) V) 3 →ₗ[RingOf (deckGroup p)] H (liftedPair p V A) 2 :=
    { toFun := δ
      map_add' := map_add δ.hom
      map_smul' := by
        intro r v
        change δ (r • v) = r • (show H (liftedPair p V A) 2 from δ v)
        erw [hn,hm]
        exact lin r v }
  have : IsIso δ := by unfold δ; infer_instance
  let f := LinearEquiv.ofBijective F (asIso δ).toLinearEquiv.bijective
  obtain ⟨R,rows⟩ := matrixOfBases a b e f
  refine ⟨R,lo,up,h,c,u,z,w,fun i => ⟨hz i,hw i⟩,lc,uc,?_⟩
  intro δ' i
  have row := rows i
  rw [ha] at row
  refine row.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [hb,hm]
  rfl
end Sign

theorem rebase {n : ℕ} {A R : FiniteGL (RingOf (Pi1 B.M x)) n}
    (h : exhibits D x ⟨n,A⟩ false)
    (u v : Fin n → ℤˣ × Pi1 B.M x)
    (eq : ∀ i j, (WhiteheadGroup.signedUnit _ (u i)).val * A.val i j =
      R.val i j * (WhiteheadGroup.signedUnit _ (v j)).val) :
    exhibits D x ⟨n,R⟩ false := by
  obtain ⟨L,N,C,T,a,b,f,sa,sb,sf,l,r,_,sc,reg,i,g,hi,bi,hg,inc⟩ := h
  refine ⟨L,N,C,T,a,b,f,sa,sb,sf,l,r,by simp,sc,reg,i,g,hi,bi,hg,?_⟩
  have := sc
  let φ := g.toMonoidHom.comp i.induced
  refine changeIncidence T reg inc (fun j => ((u j).1,φ (u j).2))
    (fun j => ((v j).1,φ (v j).2)) ?_
  intro j k
  have e := eq j k
  change MonoidAlgebra.single (u j).2 (u j).1.val * A.val j k =
    R.val j k * MonoidAlgebra.single (v k).2 (v k).1.val at e
  have mapped := congrArg (MonoidAlgebra.mapDomainRingHom ℤ φ) e
  rw [map_mul,map_mul] at mapped
  simpa [φ] using mapped

theorem signed (X : Stage (Pi1 B.M x)) (h : exhibits D x X false)
    (i : Fin X.1) (a : ℤˣ × Pi1 B.M x) :
    let U := WhiteheadGroup.signedBasisChange (Pi1 B.M x) i a
    exhibits D x ⟨X.1,U * X.2⟩ false ∧ exhibits D x ⟨X.1,X.2 * U⟩ false := by
  rcases X with ⟨n,A⟩
  rcases a with ⟨s,g⟩
  dsimp only
  constructor
  · refine rebase h (fun j => if j = i then (s,g) else 1) (fun _ => 1) ?_
    intro j k
    rw [Units.val_mul,WhiteheadGroup.signedBasisChange_val,Matrix.diagonal_mul]
    split <;> simp
  · refine rebase h (fun _ => 1) (fun k => if k = i then (s,g)⁻¹ else 1) ?_
    intro j k
    rw [WhiteheadGroup.mul_signedBasisChange_apply]
    split
    · rw [map_one,Units.val_one,one_mul,map_inv,mul_assoc,
        ← WhiteheadGroup.signedUnit_val,Units.mul_inv,mul_one]
    · simp

theorem conjugateSlide {G : Type} [Group G] {n : ℕ} (i j : Fin n) (ne : i ≠ j)
    (s : ℤˣ) (g : G) :
    let U := WhiteheadGroup.signedBasisChange G i (s,g)
    U * finiteTransvection i j ne 1 =
      finiteTransvection i j ne (MonoidAlgebra.single g s.val) * U := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,finiteTransvection_val,finiteTransvection_val,
    WhiteheadGroup.signedBasisChange_val,mul_add,add_mul,mul_one,one_mul]
  congr 1
  ext a b : 1
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ha : a = i
  · by_cases hb : b = j
    · subst a b
      simp [ne.symm]
    · simp [Ne.symm hb]
  · simp [ha,Ne.symm ha]

theorem undoSign {G : Type} [Group G] {n : ℕ} (i : Fin n) (s : ℤˣ) (g : G) :
    WhiteheadGroup.signedBasisChange G i (s,g) *
      WhiteheadGroup.signedBasisChange G i (s,g⁻¹) = 1 := by
  apply Units.ext
  rw [Units.val_mul,WhiteheadGroup.signedBasisChange_val,
    WhiteheadGroup.signedBasisChange_val,Matrix.diagonal_mul_diagonal,Units.val_one,
    ← Matrix.diagonal_one]
  congr 1
  funext j
  split
  · rw [← WhiteheadGroup.signedUnit_val, ← WhiteheadGroup.signedUnit_inv_val]
    exact Units.mul_inv _
  · exact one_mul _

theorem changesOfLocalMoves
    (add : ∀ (n : ℕ) (A : FiniteGL (RingOf (Pi1 B.M x)) n), exhibits D x ⟨n,A⟩ false →
      ∀ (i j : Fin n) (ne : i ≠ j),
      let U := finiteTransvection i j ne (1 : RingOf (Pi1 B.M x))
      exhibits D x ⟨n,U * A⟩ false ∧ exhibits D x ⟨n,A * U⟩ false)
    (birth : ∀ (n : ℕ) (A : FiniteGL (RingOf (Pi1 B.M x)) n), exhibits D x ⟨n,A⟩ false →
      exhibits D x ⟨n+1,blockGL (Nat.le_succ n) A⟩ false)
    {X Y : Stage (Pi1 B.M x)} (start : exhibits D x X false)
    (path : reduction X Y) : exhibits D x Y false := by
  refine changesOfGenerators signed ?_ ?_ start path
  · rintro ⟨n,A⟩ h i j ne a
    refine slidesOfBands i j ne ?_ A h a
    intro M m g s
    have left := (signed _ m i (s,g⁻¹)).1
    have right := (signed _ m i (s,g)).2
    have l := (signed _ (add n _ left i j ne).1 i (s,g)).1
    have r := (signed _ (add n _ right i j ne).2 i (s,g⁻¹)).2
    dsimp only at l r
    rw [← mul_assoc,conjugateSlide i j ne s g,mul_assoc,
      ← mul_assoc (WhiteheadGroup.signedBasisChange _ i (s,g)),undoSign,one_mul] at l
    rw [mul_assoc M _ (finiteTransvection _ _ _ _),conjugateSlide i j ne s g,
      mul_assoc M,mul_assoc,undoSign,mul_one] at r
    exact ⟨l,r⟩
  · rintro ⟨n,A⟩ h m le
    change n ≤ m at le
    induction le with
    | refl =>
      simpa only [DirectedSystem.map_self' (fun _ _ h => blockGL (R := RingOf (Pi1 B.M x)) h)]
        using h
    | @step m le ih =>
      have t := birth m _ ih
      rw [DirectedSystem.map_map' (fun _ _ h => blockGL (R := RingOf (Pi1 B.M x)) h)] at t
      exact t

theorem markedHCobordism {B : IncomingManifold} (D : HCobordism B)
    {L N : HandleData.Closed.{0} B.M.dim} {C : Cobordism L N}
    (a : B.M ≃ₜ L.X) (b : D.val.M₁ ≃ₜ N.X) (f : D.val.W ≃ₜ C.W.X)
    (left : f ∘ D.val.incoming.incl = C.incoming.map ∘ a)
    (right : f ∘ D.val.outgoing.incl = C.outgoing.map ∘ b) :
    SurgeryData.IsHCobordism C := by
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := D.property
  let F := l.trans f.toHomotopyEquiv
  refine ⟨⟨a.symm.toHomotopyEquiv.trans F,funext fun z => ?_⟩,
    ⟨b.symm.toHomotopyEquiv.trans (r.trans f.toHomotopyEquiv),funext fun z => ?_⟩⟩
  · change f (l.toFun (a.symm z)) = _
    rw [hl,← Function.comp_apply (f := f) (g := D.val.incoming.incl),left,
      Function.comp_apply,a.apply_symm_apply]
  · change f (r.toFun (b.symm z)) = _
    rw [hr,← Function.comp_apply (f := f) (g := D.val.outgoing.incl),right,
      Function.comp_apply,b.apply_symm_apply]

/-- Any smooth realization of the two layers on the marked body carries
an invertible based incidence matrix over the incoming fundamental group. -/
theorem ofPresentation (D : HCobordism B) (x : B.M)
    {L N : HandleData.Closed.{0} B.M.dim} {C : Cobordism L N} (T : TwoLayer C 2)
    (a : B.M ≃ₜ L.X) (b : D.val.M₁ ≃ₜ N.X) (f : D.val.W ≃ₜ C.W.X)
    (sa : IsDiffeomorphism B.M.presentation L.smooth a)
    (sb : IsDiffeomorphism D.val.M₁.presentation N.smooth b)
    (sf : IsDiffeomorphism D.val.W.presentation C.W.smooth f)
    (left : f ∘ D.val.incoming.incl = C.incoming.map ∘ a)
    (right : f ∘ D.val.outgoing.incl = C.outgoing.map ∘ b) :
    ∃ X, exhibits D x X false := by
  obtain ⟨l,hl⟩ := D.property.1
  let F := l.trans f.toHomotopyEquiv
  have he := markedHCobordism D a b f left right
  have := B.connected
  have hc := LayerRemoval.connected F
  let y := f (D.val.incoming.incl x)
  let i : PointedMap B.M C.W.X x y :=
    ⟨⟨f ∘ D.val.incoming.incl,f.continuous.comp D.val.incoming.embedding.2.continuous⟩,rfl⟩
  have bi : Function.Bijective i.induced :=
    (MatrixRealize.CellStep.ofEquiv F).congr (b := i.map) (fun z => congrArg f (hl z)) x
  obtain ⟨sc,hp,e,heq⟩ := Handles.covers C.W y
  let g := (MulEquiv.ofBijective i.induced bi).trans e
  obtain ⟨A,mat⟩ := basedMatrix T hc he y hp g (Handles.incoming T hp).1
  exact ⟨⟨_,A⟩,L,N,C,T,a,b,f,sa,sb,sf,left,right,by simp,sc,hp,i,e,rfl,bi,heq,mat⟩

section Markings
open LayerRemoval.Marking SideMorse TestSphere Set

theorem bodyParam {M N : Space} {d n : ℕ} (a : M.dim = d) (b : N.dim = n)
    (f : M → N) (h : GEO12.Embedding M N f) :
    C3_1.Param (body M a).smooth (body N b).smooth f := by
  subst d n
  exact C3_1.paramEmb ((Atlas.embeddings M N f).mp h)

theorem bodyDiffeo (M : Space) {d : ℕ} (a : M.dim = d) :
    IsDiffeomorphism M.presentation (body M a).smooth id := by
  subst d
  exact ReorderData.Lower.identityDiffeo (body M rfl)

/-- Reduce the existence problem to a geometric construction on a compact
collared cobordism. Both equivalences are the given boundary maps. -/
theorem existenceOfLayers
    (build : ∀ {d : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
      (K : Collared C), 5 ≤ d → ConnectedSpace L.X → SurgeryData.IsHCobordism C →
      ∀ J : Height (closedRegion K), ∀ xs, Ordered J xs →
      (∀ x ∈ xs, x.1 = 2 ∨ x.1 = 3) → Nonempty (TwoLayer C 2)) :
    TwoLevelSpec.existence := by
  intro B D hd x
  let W := body D.val.W D.val.incoming.dim
  have dim := Nat.succ.inj (D.val.outgoing.dim.symm.trans D.val.incoming.dim)
  let L : HandleData.Closed B.M.dim :=
    ⟨body B.M rfl,B.closed.1,(boundary_eq _ _).trans B.closed.2⟩
  let N : HandleData.Closed B.M.dim :=
    ⟨body D.val.M₁ dim,D.val.closed₁.1,(boundary_eq _ _).trans D.val.closed₁.2⟩
  obtain ⟨F,G,hF,hG,sep,cov⟩ := C3_1.makeEnds (A := L) (B := N) W
    D.val.incoming.incl D.val.outgoing.incl
    (bodyParam rfl D.val.incoming.dim _ D.val.incoming.embedding)
    (bodyParam dim D.val.incoming.dim _ D.val.outgoing.embedding)
    (fun a b eq => disjoint_left.mp D.val.disjoint (mem_range_self a) ⟨b,eq.symm⟩)
    ((boundary_eq _ _).trans D.val.boundary)
  let C : Cobordism L N := ⟨W,D.val.compact,F,G,sep,cov⟩
  let K : Collared C := by
    refine ⟨?_,?_⟩
    · change HandleData.Collar L.smooth W F.map
      rw [hF]
      exact LayerRemoval.Marking.collar rfl D.val.incoming.dim _ D.val.incomingCollar.property.choose
    · change HandleData.Collar N.smooth W G.map
      rw [hG]
      exact LayerRemoval.Marking.collar dim D.val.incoming.dim _ D.val.outgoingCollar.property.choose
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := D.property
  have left : ∀ z, l.toFun z = F.map z := fun z => (hl z).trans (congrFun hF z).symm
  have right : ∀ z, r.toFun z = G.map z := fun z => (hr z).trans (congrFun hG z).symm
  obtain ⟨J,xs,o,only⟩ := LayerRemoval.two (closedRegion K) (by omega) B.connected
    ⟨l,left⟩ ⟨r,right⟩
  obtain ⟨T⟩ := build K hd B.connected ⟨⟨l,funext left⟩,⟨r,funext right⟩⟩ J xs o only
  exact ofPresentation D x T (Homeomorph.refl _) (Homeomorph.refl _) (Homeomorph.refl _)
    (bodyDiffeo _ rfl) (bodyDiffeo _ dim) (bodyDiffeo _ D.val.incoming.dim) hF.symm hG.symm


open JointTopology.MorseData Topology

/-- With no critical points the regular flow supplies the product,
including the parametrization on a smaller incoming collar. -/
theorem emptyOfRegular {d : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (K : Collared C) (hd : 5 ≤ d) (J : Height (closedRegion K))
    (reg : regular (closedRegion K) J.h 0 1) :
    ∃ T : TwoLayer C 2, T.lower.marks = [] ∧ T.upper.marks = [] := by
  let F := J.flow
  have bot (x : L.X) : J.h (C.incoming.map x) = 0 := by
    change C.incoming.map x ∈ level J.h 0
    rw [J.bottom]
    exact mem_range_self x
  let e : L.X → level J.h 0 := fun x => ⟨C.incoming.map x, bot x⟩
  have sur : Function.Surjective e := by
    intro z
    obtain ⟨x,hx⟩ := J.bottom.subset z.property
    exact ⟨x,Subtype.ext hx⟩
  let zero : Ico (0 : ℝ) K.left.width := ⟨0,le_rfl,K.left.pos⟩
  let sec := fun x : L.X => (x,zero)
  have base : K.left.j ∘ sec = C.incoming.map := funext K.left.base
  have ce : Continuous C.incoming.map := by
    rw [← base]
    exact K.left.product.1.continuous.comp (continuous_id.prodMk continuous_const)
  have : CompactSpace L.X := L.closed.1
  have : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  have : T2Space (closedRegion K).W.X := C.W.smooth.topologicalManifold.hausdorff
  have inj : Function.Injective e := fun _ _ h =>
    C.incoming.embedding.2.1 (Subtype.ext (congrArg (fun z : level J.h 0 => z.val) h))
  have ce' : Continuous e := ce.subtype_mk bot
  let home := (Equiv.ofBijective e ⟨inj,sur⟩).toHomeomorphOfIsInducing
    (ce'.isClosedEmbedding inj).isInducing
  let E := home.prodCongr (Homeomorph.refl unitInterval)
  obtain ⟨travel,chartsFlow⟩ := F.travel 0 1 le_rfl le_rfl reg
  obtain ⟨emb,cover,smooth⟩ := chartsFlow 0 ⟨le_rfl,zero_le_one⟩
  let j := fun p : L.X × unitInterval => F.move (C.incoming.map p.1) p.2.val
  have onto : Function.Surjective j := by
    intro x
    obtain ⟨⟨z,t⟩,h⟩ := cover.symm.subset (show x ∈ slab J.h 0 1 from J.bounds x)
    obtain ⟨a,rfl⟩ := sur z
    exact ⟨(a,t),h⟩
  have prod : initialProduct L C.W j := by
    refine ⟨⟨⟨emb.comp E.isEmbedding,?_⟩,?_⟩,onto⟩
    · rw [onto.range_eq]
      exact isOpen_univ
    intro z n U f x hx
    refine Iff.trans ?_ (smooth (E z) n U (E ∘ f) x (congrArg E hx))
    have m := K.left.product.2 _ n U (sec ∘ (Prod.fst ∘ f)) x rfl
    rw [← Function.comp_assoc K.left.j sec,base] at m
    have c : ambient Subtype.val U (Prod.snd ∘ (sec ∘ (Prod.fst ∘ f))) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => (0 : ℝ),contDiffOn_const,Filter.EventuallyEq.rfl⟩
    exact and_congr_left' ((and_iff_left c).symm.trans m)
  have top : range (fun a => j (a,1)) = range C.outgoing.map := by
    change _ = range (closedRegion K).hi
    rw [← J.top]
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact (travel _ (J.bounds _) 1 ⟨zero_le_one,le_rfl⟩).1
    intro hx
    obtain ⟨⟨a,t⟩,rfl⟩ := onto x
    have ht : t.val = 1 := (travel _ (J.bounds (C.incoming.map a)) t.val t.property).1.symm.trans hx
    exact ⟨a,congrArg (fun t : unitInterval => j (a,t)) (Subtype.ext ht.symm)⟩
  let P : Cylinder C := ⟨j,prod,fun x => by
    change F.move (C.incoming.map x) 0 = _
    rw [← bot x,F.stay],top⟩
  let δ := min J.width.val K.left.width / 2
  have small : δ < min J.width.val K.left.width :=
    half_lt_self (lt_min J.width.property.1 K.left.pos)
  have a := (lt_min_iff.mp small).1
  have b := (lt_min_iff.mp small).2
  refine ⟨MatrixRealize.emptyLayers P K (by omega)
    ⟨1,δ,one_pos,half_pos (lt_min J.width.property.1 K.left.pos),
      (a.trans J.width.property.2).le,by rw [one_mul]; exact b,?_⟩,rfl,rfl⟩
  intro x t s ht hs
  rw [one_mul] at hs
  change F.move (C.incoming.map x) t.val = _
  rw [← hs]
  exact ((J.ends t (ht.trans_lt a)).1 x s hs).2


theorem completeWindow {d : ℕ} {R : Region.{0} d} (hd : 5 ≤ d) {J : Height R}
    {xs : List SideMorse.Group} (run : Runs J 0 1 xs) (ord : Sorted xs)
    (only : ∀ x ∈ xs, x.1 = 2 ∨ x.1 = 3) :
    ∃ W : Window J 2 (d-2), W.c = 1 ∧ W.tail = [] := by
  have stop {u v : ℝ} (h : Runs J u v []) : u = v := by cases h; rfl
  cases xs with
  | nil => exact (zero_ne_one (stop run)).elim
  | cons x ys =>
    obtain ⟨k,n⟩ := x
    obtain ⟨b,g,L,T⟩ := runsHead run
    have pair := List.pairwise_cons.mp ord
    have rest : ∀ z ∈ ys, k < z.1 ∧ (z.1 = 2 ∨ z.1 = 3) :=
      fun z hz => ⟨pair.1 z hz,only z (List.mem_cons_of_mem _ hz)⟩
    rcases only (k,n) (List.mem_cons_self ..) with h|h
    · change k = 2 at h
      subst k
      obtain ⟨W,_,_,_,e⟩ := readWindow L T ord (j := d-2) (by omega)
      have nil : W.tail = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        have large := W.large z hz
        have mem : z ∈ ys := by
          rcases e with eq|⟨_,eq⟩
          · rw [eq]; exact List.mem_cons_of_mem _ hz
          · rwa [eq]
        have := (rest z mem).2
        omega
      refine ⟨W,?_,nil⟩
      have later := W.later
      rw [nil] at later
      exact stop later
    · change k = 3 at h
      subst k
      have nil : ys = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        have := rest z hz
        omega
      subst ys
      have endTime := stop T
      subst b
      obtain ⟨A,B,H⟩ := layerOfBatch L (j := d-2) (by omega)
      exact ⟨⟨0,1,0,n,_,g,∅,∅,A,B,[],.empty _,H,.nil _,List.Pairwise.nil,
        fun z hz => by simp at hz⟩,rfl,rfl⟩

/-- The remaining geometric step concerns a single cut between two
quadratic batches. In particular no choice of lifted bases is required. -/
theorem existenceOfWindow
    (build : ∀ {d : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
      (K : Collared C), 5 ≤ d → ConnectedSpace L.X → SurgeryData.IsHCobordism C →
      ∀ J : Height (closedRegion K), ∀ W : Window J 2 (d-2),
        W.c = 1 → W.tail = [] → Nonempty (TwoLayer C 2)) : TwoLevelSpec.existence := by
  apply existenceOfLayers
  intro d L N C K hd conn hc J xs ord only
  rcases ord with ⟨run|⟨_,reg⟩,sorted⟩
  · obtain ⟨W,t,last⟩ := completeWindow hd run sorted only
    exact build K hd conn hc J W t last
  · obtain ⟨T,_⟩ := emptyOfRegular K hd J reg
    exact ⟨T⟩

theorem existence : TwoLevelSpec.existence := by
  apply existenceOfWindow
  intro d L N C K hd conn hc
  exact WindowToHandles.build K hd conn hc (closedRegion K)
    (inferInstanceAs (IsEmpty (ULift.{0} Empty))) rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

end Markings

theorem changes : TwoLevelSpec.changes := by
  intro B D hd x X Y h path
  exact changesOfLocalMoves (MarkedSlides.add B D hd x)
    (MarkedStabilization.birth B D hd x) h path

end IndexGeometry.TOP08.TwoLevel
namespace IndexGeometry.TOP08.TwoLevel
section Counts
open JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.LocalDegree JointTopology.ChartSignSpec
open MatrixDualSpec (bottom seqL incidenceAt)
open private JointTopology.LocalDegree.gen_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2
open private IndexGeometry.TOP08.MatrixDualIncidence.coords
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixDualIncidence

variable {d k n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
  {D : Type} [TopologicalSpace D] {p : D → C.W.X}

abbrev Low (T : TwoLayer C k) := {m // m ∈ T.lower.marks}
abbrev High (T : TwoLayer C k) := {m // m ∈ blocks T.upper}

def moved (T : TwoLayer C k) (φ : ReorderData.Lower.LevelPath T.middle)
    (a : High T) (x : Surface k) :=
  φ.act 1 (a.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))

def contacts (T : TwoLayer C k) (a : Surface k → T.middle.X) (b : Low T) :=
  {x | T.lower.outgoing.map (a x) ∈ b.val.2 '' belt k (d+1-k)}

/-- Extend each prescribed lifted core to the entire lower block.
The point over the origin determines the correct translate. -/
theorem liftBlocks [ConnectedSpace D] (T : TwoLayer C k) (hp : regularCover p)
    (lo : Fin n ≃ Low T)
    (c : Fin n → (diskPair k ⟶ liftedPair p (range T.upper.old) (bottom T)))
    (hc : ∀ i x, p ((c i).map x).val = (T.upper.old ∘ T.lower.afterStrip)
      ((lo i).val.2 (axis k (d+1-k) (OneLayer.coord k x)))) :
    ∃ l : Low T → Handle k (d+1-k) → D,
      (∀ i, Continuous (l i) ∧ p ∘ l i = (T.upper.old ∘ T.lower.afterStrip) ∘ i.val.2) ∧
      ∀ i x, ((c i).map x).val = l (lo i) (axis k (d+1-k) (OneLayer.coord k x)) := by
  obtain ⟨⟨_,⟨a,ha⟩,_⟩,_⟩ := Handles.stages T hp
  let z : (diskPair k).space := ⟨0,by simp⟩
  let : Nonempty (diskPair k).space := ⟨z⟩
  let : ContractibleSpace (diskPair k).space := JointTopology.Singular.diskContractible _
  let core := fun x => axis k (d+1-k) (OneLayer.coord k x)
  have hit (i : Fin n) : ∃ g : deckGroup p, g.val (a (lo i) (core z)) = ((c i).map z).val :=
    hp.2 _ _ ((congrFun (ha (lo i)).2 (core z)).trans (hc i z).symm)
  choose g hg using hit
  let l := fun b : Low T => (g (lo.symm b)).val ∘ a b
  have hl (b : Low T) : Continuous (l b) ∧
      p ∘ l b = (T.upper.old ∘ T.lower.afterStrip) ∘ b.val.2 :=
    ⟨(g _).val.continuous.comp (ha b).1,funext fun x =>
      ((g _).property _).trans (congrFun (ha b).2 x)⟩
  refine ⟨l,hl,fun i => ?_⟩
  have cc : Continuous core := by unfold core axis OneLayer.coord; fun_prop
  have eq := (P202.Topology.covering_to_library hp.1).eq_of_comp_eq
    (continuous_subtype_val.comp (c i).map.hom.continuous) ((hl (lo i)).1.comp cc)
    (funext fun x => (hc i x).trans (congrFun (hl (lo i)).2 (core x)).symm) z
    (by simpa [l,Function.comp_def] using (hg i).symm)
  exact congrFun eq

/-- Keep all signs on a given deck sheet in the same orientation
conventions. The same lifted sphere is used for all lower handles. -/
def Counted (T : TwoLayer C k) (p : D → C.W.X)
    (a : Surface k → T.middle.X) (b : Low T)
    (y : Surface k → D) (l : Handle k (d+1-k) → D)
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ))) (o : H (punctured k) k)
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (r : BandSpec.RingOf (deckGroup p)) : Prop :=
  let P := contacts T a b
  let v := absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w)
  ∃ f : Surface k → E k,
    (∀ x z, T.lower.outgoing.map (a x) = b.val.2 z → f x = z.1.val) ∧
    ∃ α : ∀ x : P, Chart k x.val, (∀ x : P, BeltCount.transverse (α x) f) ∧
    P.Finite ∧ (∀ x : P, ∃! g : deckGroup p, y x.val ∈ (g.val ∘ l) '' belt k (d+1-k)) ∧
    ∀ g : deckGroup p,
      let U := {x | y x ∈ (g.val ∘ l) '' belt k (d+1-k)}
      ∃ (fin : U.Finite) (s : U → ℤˣ) (t : ℤˣ) (R : U → E k ≃L[ℝ] E k),
      Signed ℤ (BeltCount.standard k) t o ∧
      ∃ inc : U ⊆ P,
      (∀ x : U, Signed ℤ (α ⟨x.val,inc x.property⟩) (s x)
        (restrictPoint ℤ (mem_univ x.val) k v) ∧
        Germ (f ∘ (α ⟨x.val,inc x.property⟩).e) (R x)) ∧
      letI := fin.fintype
      r.coeff g = ∑ x : U, (s x).val * t.val * LinearSignSpec.sign (R x)

def TransverseMatrix (T : TwoLayer C k) (p : D → C.W.X)
    (φ : ReorderData.Lower.LevelPath T.middle)
    (R : MatrixRealize.Square (deckGroup p) n) : Prop :=
  ∃ (lo : Fin n ≃ Low T) (hi : Fin n ≃ High T)
    (l : Fin n → Handle k (d+1-k) → D) (o : Fin n → H (punctured k) k),
    (∀ j, Continuous (l j) ∧
      p ∘ l j = (T.upper.old ∘ T.lower.afterStrip) ∘ (lo j).val.2 ∧ IsGenerator ℤ (o j)) ∧
    ∀ i, ∃ (y : Surface k → D) (w : H (diskPair (k+1)) (↑(k+1 : ℕ)))
      (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1)))),
      Continuous y ∧
      (∀ x, p (y x) = (T.upper.old ∘ T.lower.afterStrip)
        (T.lower.outgoing.map (moved T φ (hi i) x))) ∧
      IsGenerator ℤ w ∧
      ∀ j, Counted T p (moved T φ (hi i)) (lo j) y (l j) w (o j) e (R i j)

def NormalRegular (T : TwoLayer C k) (φ : ReorderData.Lower.LevelPath T.middle) : Prop :=
  ∀ a : High T, ∀ b : Low T,
    ∃ f : Surface k → E k,
      (∀ x r, T.lower.outgoing.map (moved T φ a x) = b.val.2 r → f x = r.1.val) ∧
      ∃ α : ∀ x : contacts T (moved T φ a) b, Chart k x.val,
        ∀ x, BeltCount.transverse (α x) f

theorem shiftDisk (T : TwoLayer C k) (φ : ReorderData.Lower.LevelPath T.middle)
    (hp : regularCover p) (m : High T)
    (u : diskPair (k+1) ⟶ liftedPair p (range id) (range T.upper.old))
    (hu : ∀ x, p (u.map x).val = m.val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x))) :
    ∃ v : diskPair (k+1) ⟶ liftedPair p (range id) (range T.upper.old),
      pushH (↑(k+1 : ℕ)) v = pushH (↑(k+1 : ℕ)) u ∧
      ∀ x : Surface k, p (v.map x.val).val =
        T.upper.old (T.intermediate.outgoing.map (moved T φ m x)) := by
  let A := Handles.Position.attach m.val.1
  have cont : Continuous (fun z : Surface k × unitInterval => φ.act z.2.val (A z.1)) := by
    simpa only [Function.comp_def,φ.eval] using
      continuous_snd.comp (φ.track.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd : Continuous
          (Prod.snd : Surface k × unitInterval → unitInterval))).prodMk
          ((Handles.Position.attachCont m.val.1).comp continuous_fst)))
  have out : Continuous T.intermediate.outgoing.map :=
    continuous_subtype_val.comp (continuous_iff_continuousAt.mpr
      fun x => (T.intermediate.outgoing.embedding.1 x).1)
  have old := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.continuous
  refine Handles.moveCore hp u ⟨fun z => T.upper.old
    (T.intermediate.outgoing.map (φ.act z.2.val (A z.1))),old.comp (out.comp cont)⟩
    (fun x => ?_) (fun _ _ => ⟨_,rfl⟩)
  change _ = T.upper.old (T.intermediate.outgoing.map (φ.act 0 (A x)))
  rw [φ.zero]
  exact Incidence.intersectionMatrix.2.1 T m u hu x

theorem recount [ConnectedSpace D] (T : TwoLayer C k)
    (hk : 1 ≤ k) (hp : regularCover p) {R : MatrixRealize.Square (deckGroup p) n}
    (h : incidenceAt T p R)
    (φ : ReorderData.Lower.LevelPath T.middle) (reg : NormalRegular T φ) :
    TransverseMatrix T p φ R := by
  obtain ⟨lo,hi,seq,c,u,z,w,gen,lc,uc,rows⟩ := h
  obtain ⟨l,hl,core⟩ := liftBlocks T hp lo c lc
  have center : IsIso (pushH k (intoLocal k)) := by
    have := DiskProduct.diskToLocal ℤ k
    exact (quasiIsoAt_iff_isIso_homologyMap _ (k : ℤ)).mp (by infer_instance :
      QuasiIsoAt (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (intoLocal k)) (k : ℤ))
  let o := fun j : Low T => pushH k (intoLocal k) (z (lo.symm j))
  have genO (j : Low T) : IsGenerator ℤ (o j) :=
    (JointTopology.LocalDegree.gen_iff ℤ (pushH k (intoLocal k)) _).mpr (gen _).1
  obtain ⟨z',c',hz,hc,m,act,b,hb,entry⟩ := Incidence.intersectionMatrix.2.2 T hk hp seq l hl o genO
  let := m
  have same (j : Fin n) : c' (lo j) = c j := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext ((hc _ x).trans (core j x).symm)
  have sign (j : Fin n) : z' (lo j) = z j := by
    apply (ConcreteCategory.bijective_of_isIso (pushH k (intoLocal k))).1
    simpa only [o,lo.symm_apply_apply] using (hz (lo j)).2
  let δ := connecting seq (↑(k+1 : ℕ)) k (by simp) ≫
    pushH k (forgetOuter p (bottom T) (range T.upper.old))
  have coord (i j : Fin n) :
      b.repr (δ (pushH (↑(k+1 : ℕ)) (u i) (w i))) (lo j) = R i j := by
    apply (IndexGeometry.TOP08.MatrixDualIncidence.coords b lo _ (R i)).mp _ j
    simp_rw [act,hb,same,sign]
    exact rows i
  refine ⟨lo,hi,l ∘ lo,o ∘ lo,fun j =>
    ⟨(hl _).1,(hl _).2,genO _⟩,fun i => ?_⟩
  obtain ⟨v,eq,hv⟩ := shiftDisk T φ hp (hi i) (u i) (uc i)
  obtain ⟨e,K,hK,_,proj,readout⟩ := entry v (w i) (gen i).2 (moved T φ (hi i)) hv
  let lift : Surface k → fullLift p (range T.upper.old) := fun x =>
    ⟨(v.map x.val).val,v.mapsTo x.property⟩
  have cl : Continuous lift :=
    (continuous_subtype_val.comp (v.map.hom.continuous.comp continuous_subtype_val)).subtype_mk _
  refine ⟨fun x => (K (1,lift x)).val,w i,e,
    continuous_subtype_val.comp (hK.1.comp (continuous_const.prodMk cl)),proj,(gen i).2,?_⟩
  intro j
  rw [← coord i j]
  obtain ⟨f,hf,α,tr⟩ := reg (hi i) (lo j)
  refine ⟨f,hf,α,tr,?_⟩
  rw [← eq]
  exact (readout (lo j)).2 f hf α tr

/-- Compute all entries after one common perturbation, with exactly
the prescribed lifts, order and generators of the input matrix. -/
theorem transverseMatrix [ConnectedSpace D] (T : TwoLayer C k)
    (hk : 1 ≤ k) (hp : regularCover p) {R : MatrixRealize.Square (deckGroup p) n}
    (h : incidenceAt T p R)
    (O : Set (T.middle.X × T.middle.X)) (ho : IsOpen O) (diag : ∀ x, (x,x) ∈ O) :
    ∃ φ : ReorderData.Lower.LevelPath T.middle,
      (∀ t : unitInterval, ∀ x, (x,φ.act t.val x) ∈ O) ∧ TransverseMatrix T p φ R := by
  obtain ⟨φ,small,reg⟩ := Handles.Position.general T hk O ho diag
  exact ⟨φ,small,recount T hk hp h φ reg⟩

private lemma sheetCard {X : Type} [Fintype X] (m : X → ℤ)
    (units : ∀ x, m x = 1 ∨ m x = -1)
    (noPair : ∀ x y, x ≠ y → m x ≠ -m y)
    (nonneg : 0 ≤ ∑ x, m x) : (Fintype.card X : ℤ) = ∑ x, m x := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => simp
  | inr h =>
    obtain ⟨a⟩ := h
    have constant (x : X) : m x = m a := by
      by_cases hx : x = a
      · rw [hx]
      have := noPair x a hx
      have := units x
      have := units a
      omega
    rw [Finset.sum_congr rfl (fun x _ => constant x),Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul] at nonneg ⊢
    rcases units a with h|h <;> rw [h] at nonneg ⊢ <;> simp at nonneg ⊢
    omega

/-- Opposite local signs measured against a common boundary orientation
and common belt lift. The two charts may have different orientations. -/
def OppositeHits (T : TwoLayer C k) (p : D → C.W.X)
    (a : Surface k → T.middle.X) (b : Low T)
    (y : Surface k → D) (l : Handle k (d+1-k) → D)
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ)))
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1)))) : Prop :=
  let v := absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w)
  ∃ (g : deckGroup p) (x z : Surface k), x ≠ z ∧
    x ∈ contacts T a b ∧ z ∈ contacts T a b ∧
    y x ∈ (g.val ∘ l) '' belt k (d+1-k) ∧ y z ∈ (g.val ∘ l) '' belt k (d+1-k) ∧
    ∃ f : Surface k → E k,
      (∀ t r, T.lower.outgoing.map (a t) = b.val.2 r → f t = r.1.val) ∧
      ∃ (α : Chart k x) (β : Chart k z) (s u : ℤˣ) (A B : E k ≃L[ℝ] E k),
        Signed ℤ α s (restrictPoint ℤ (mem_univ x) k v) ∧
        Signed ℤ β u (restrictPoint ℤ (mem_univ z) k v) ∧
        Germ (f ∘ α.e) A ∧ Germ (f ∘ β.e) B ∧
        s.val * LinearSignSpec.sign A = -(u.val * LinearSignSpec.sign B)

theorem sheetSize {T : TwoLayer C k} {a : Surface k → T.middle.X} {b : Low T}
    {y : Surface k → D} {l : Handle k (d+1-k) → D} {w o e}
    {r : BandSpec.RingOf (deckGroup p)}
    (count : Counted T p a b y l w o e r)
    (none : ¬ OppositeHits T p a b y l w e) (g : deckGroup p) (pos : 0 ≤ r.coeff g) :
    ({x | y x ∈ (g.val ∘ l) '' belt k (d+1-k)}.ncard : ℤ) = r.coeff g := by
  classical
  obtain ⟨f,hf,α,_,_,_,readout⟩ := count
  obtain ⟨fin,s,t,A,_,sub,sign,sum⟩ := readout g
  let U := {x | y x ∈ (g.val ∘ l) '' belt k (d+1-k)}
  let : Fintype U := fin.fintype
  rw [← Set.fintypeCard_eq_ncard (s := U),sum]
  rw [sum] at pos
  refine sheetCard _ ?_ ?_ pos
  · intro x
    unfold LinearSignSpec.sign
    rcases Int.units_eq_one_or (s x) with h|h <;>
      rcases Int.units_eq_one_or t with h'|h' <;> rw [h,h'] <;> split <;> norm_num
  intro x z ne eq
  refine none ⟨g,x.val,z.val,fun h => ne (Subtype.ext h),sub x.property,sub z.property,
    x.property,z.property,f,hf,_,_,_,_,_,_,(sign x).1,(sign z).1,(sign x).2,(sign z).2,?_⟩
  apply mul_left_cancel₀ t.ne_zero
  linear_combination eq

/-- In an identity row the only unpaired point is the distinguished
diagonal crossing. No cancellation between different labels is used. -/
theorem cleanEntry {T : TwoLayer C k} {a : Surface k → T.middle.X} {b : Low T}
    {y : Surface k → D} {l : Handle k (d+1-k) → D} {w o e}
    {i j : Fin n}
    (count : Counted T p a b y l w o e ((1 : MatrixRealize.Square (deckGroup p) n) i j))
    (none : ¬ OppositeHits T p a b y l w e) :
    (i = j → ∃ x, contacts T a b = {x} ∧ y x ∈ l '' belt k (d+1-k)) ∧
    (i ≠ j → contacts T a b = ∅) := by
  classical
  have card (g : deckGroup p) :
      {x | y x ∈ (g.val ∘ l) '' belt k (d+1-k)}.ncard =
        if i = j ∧ g = 1 then 1 else 0 := by
    have h : ((1 : MatrixRealize.Square (deckGroup p) n) i j).coeff g =
        if i = j ∧ g = 1 then 1 else 0 := by
      by_cases h : i = j <;>
        simp [Matrix.one_apply,h,MonoidAlgebra.one_def,MonoidAlgebra.coeff_single,Finsupp.single_apply,eq_comm]
    have c := sheetSize count none g (by rw [h]; split <;> omega)
    rw [h] at c
    split at c <;> split <;> first | omega | contradiction
  obtain ⟨f,hf,α,tr,fin,uniq,each⟩ := count
  have restrict (x : Surface k) (hx : x ∈ contacts T a b) :
      i = j ∧ y x ∈ l '' belt k (d+1-k) := by
    obtain ⟨g,hg,_⟩ := uniq ⟨x,hx⟩
    have pos := (Set.ncard_pos (each g).choose).mpr ⟨x,hg⟩
    rw [card] at pos
    split at pos
    · rename_i hit
      obtain ⟨eq,rfl⟩ := hit
      exact ⟨eq,hg⟩
    · omega
  constructor
  · intro eq
    obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp ((card 1).trans (ite_eq_left ⟨eq,rfl⟩))
    have sing : {t | y t ∈ l '' belt k (d+1-k)} = {x} := hx
    have sub : {t | y t ∈ l '' belt k (d+1-k)} ⊆ contacts T a b := by
      obtain ⟨_,_,_,_,_,inc,_⟩ := each 1
      exact inc
    exact ⟨x,(Set.Subset.antisymm (fun t ht => (restrict t ht).2) sub).trans sing,
      show x ∈ {t | y t ∈ l '' belt k (d+1-k)} from sing.symm ▸ mem_singleton _⟩
  · exact fun ne => Set.eq_empty_of_forall_notMem fun x hx => ne (restrict x hx).1

def SingleContact (T : TwoLayer C k) (a : Surface k → T.middle.X) (b : Low T) : Prop :=
  ∃ x, contacts T a b = {x} ∧
    ∃ (f : Surface k → E k) (α : Chart k x),
      (∀ t r, T.lower.outgoing.map (a t) = b.val.2 r → f t = r.1.val) ∧
      BeltCount.transverse α f

def Isolated (T : TwoLayer C k) (a : Surface k → T.middle.X) (b : Low T) : Prop :=
  SingleContact T a b ∧ ∀ c : Low T, c ≠ b → contacts T a c = ∅

/-- A geometric alternative for a whole row, including all other belts.
In the second case the same two lifted branches pass through both points. -/
theorem rowAlternative {T : TwoLayer C k} {a : Surface k → T.middle.X}
    {lo : Fin n ≃ Low T} {i : Fin n}
    {y : Surface k → D} {l : Fin n → Handle k (d+1-k) → D} {w e} {o : Fin n → H (punctured k) k}
    (counts : ∀ j, Counted T p a (lo j) y (l j) w (o j) e
      ((1 : MatrixRealize.Square (deckGroup p) n) i j)) :
    Isolated T a (lo i) ∨ ∃ j, OppositeHits T p a (lo j) y (l j) w e := by
  classical
  by_cases pair : ∃ j, OppositeHits T p a (lo j) y (l j) w e
  · exact .inr pair
  have entry := fun j => cleanEntry (counts j) (fun h => pair ⟨j,h⟩)
  left
  constructor
  · obtain ⟨x,single,_⟩ := (entry i).1 rfl
    obtain ⟨f,norm,α,tr,_⟩ := counts i
    have hx : x ∈ contacts T a (lo i) := by rw [single]; simp
    exact ⟨x,single,f,α ⟨x,hx⟩,norm,tr _⟩
  · intro c ne
    obtain ⟨j,rfl⟩ := lo.surjective c
    exact (entry j).2 (fun eq => ne (congrArg lo eq.symm))

/-- The equal-label conclusion of the coefficient computation supplies
the covering condition for the Whitney disk on any parametrization of
the two sheets in the middle level. -/
theorem sameLabel [SimplyConnectedSpace D] {T : TwoLayer C k}
    (hp : regularCover p) {a : Surface k → T.middle.X} {b : Low T}
    {y : Surface k → D} {l : Handle k (d+1-k) → D}
    (cy : Continuous y)
    (py : ∀ x, p (y x) = (T.upper.old ∘ T.lower.afterStrip) (T.lower.outgoing.map (a x)))
    (cl : Continuous l)
    (pl : p ∘ l = (T.upper.old ∘ T.lower.afterStrip) ∘ b.val.2)
    {g : deckGroup p} {x z : Surface k}
    (hx : y x ∈ (g.val ∘ l) '' belt k (d+1-k))
    (hz : y z ∈ (g.val ∘ l) '' belt k (d+1-k))
    {M : GEO12.Manifold} (j : C(M,C.W.X)) (f : T.middle.X → M)
    (hj : ∀ t, j (f t) = (T.upper.old ∘ T.lower.afterStrip) (T.lower.outgoing.map t))
    (inj : Function.Injective j)
    {r : ℕ} (A : Belt.Sphere M k) (B : Belt.Sphere M r)
    (u : A.domain ≃ₜ Surface k) (v : B.domain ≃ₜ ↥(belt k (d+1-k)))
    (ha : ∀ t, A.incl t = f (a (u t)))
    (hb : ∀ t, j (B.incl t) = (T.upper.old ∘ T.lower.afterStrip) (b.val.2 (v t).val)) :
    Belt.SameLabel j A B (f (a x)) (f (a z)) := by
  let Y : C(A.domain,D) := ⟨y ∘ u,cy.comp u.continuous⟩
  let Z : C(B.domain,D) := ⟨fun t => g.val (l (v t).val),
    g.val.continuous.comp (cl.comp (continuous_subtype_val.comp v.continuous))⟩
  have qY (t) : p (Y t) = j (A.incl t) := by rw [ha,hj]; exact py _
  have qZ (t) : p (Z t) = j (B.incl t) := by
    rw [hb]
    exact (g.property _).trans (congrFun pl _)
  refine ⟨D,_,inferInstance,p,P202.Topology.covering_to_library hp.1,Y,Z,
    funext qY,funext qZ,?_⟩
  have meet (s : Surface k) (hs : y s ∈ (g.val ∘ l) '' belt k (d+1-k)) :
      ∃ t w, A.incl t = f (a s) ∧ B.incl w = f (a s) ∧ Y t = Z w := by
    obtain ⟨r,hr,er⟩ := hs
    obtain ⟨t,rfl⟩ := u.surjective s
    obtain ⟨w,hw⟩ := v.surjective ⟨r,hr⟩
    have eq : Y t = Z w := by
      change y (u t) = g.val (l (v w).val)
      rw [hw]
      exact er.symm
    refine ⟨t,w,ha t,inj ?_,eq⟩
    rw [← qZ,← eq,qY,ha]
  intro q hq
  rcases Set.mem_insert_iff.mp hq with rfl|h
  · exact meet x hx
  · rw [Set.mem_singleton_iff.mp h]
    exact meet z hz

/-- Simultaneous position of the upper spheres for an identity matrix.
Either all are isolated on their assigned belts, or one row admits a
pair with opposite local signs in the same lifted lower block. -/
def IdentityPosition (T : TwoLayer C k) (p : D → C.W.X) (n : ℕ)
    (φ : ReorderData.Lower.LevelPath T.middle) : Prop :=
  ∃ (lo : Fin n ≃ Low T) (hi : Fin n ≃ High T),
    (∀ i, Isolated T (moved T φ (hi i)) (lo i)) ∨
    ∃ (i j : Fin n) (y : Surface k → D) (l : Handle k (d+1-k) → D)
      (w : H (diskPair (k+1)) (↑(k+1 : ℕ)))
      (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1)))),
      Continuous y ∧
      (∀ x, p (y x) = (T.upper.old ∘ T.lower.afterStrip)
        (T.lower.outgoing.map (moved T φ (hi i) x))) ∧
      Continuous l ∧ p ∘ l = (T.upper.old ∘ T.lower.afterStrip) ∘ (lo j).val.2 ∧
      IsGenerator ℤ w ∧ OppositeHits T p (moved T φ (hi i)) (lo j) y l w e

theorem positionOfCounts {T : TwoLayer C k}
    {φ : ReorderData.Lower.LevelPath T.middle}
    (h : TransverseMatrix T p φ (1 : MatrixRealize.Square (deckGroup p) n)) :
    IdentityPosition T p n φ := by
  classical
  obtain ⟨lo,hi,l,o,hl,row⟩ := h
  refine ⟨lo,hi,?_⟩
  by_cases all : ∀ i, Isolated T (moved T φ (hi i)) (lo i)
  · exact Or.inl all
  obtain ⟨i,fail⟩ := not_forall.mp all
  obtain ⟨y,w,e,cy,py,gen,counts⟩ := row i
  obtain ⟨j,pair⟩ := (rowAlternative (lo := lo) (i := i) counts).resolve_left fail
  exact .inr ⟨i,j,y,l j,w,e,cy,py,(hl j).1,(hl j).2.1,gen,pair⟩

theorem identityPosition [ConnectedSpace D] (T : TwoLayer C 2) (hp : regularCover p)
    (h : MatrixRealizeSpec.incidence T p (1 : MatrixRealize.Square (deckGroup p) n))
    (O : Set (T.middle.X × T.middle.X)) (ho : IsOpen O) (diag : ∀ x, (x,x) ∈ O) :
    ∃ φ : ReorderData.Lower.LevelPath T.middle,
      (∀ t : unitInterval, ∀ x, (x,φ.act t.val x) ∈ O) ∧ IdentityPosition T p n φ := by
  classical
  obtain ⟨φ,small,hφ⟩ := transverseMatrix T (by decide) hp
    (R := (1 : MatrixRealize.Square (deckGroup p) n)) h O ho diag
  exact ⟨φ,small,positionOfCounts hφ⟩

def totalContacts (T : TwoLayer C k) (φ : ReorderData.Lower.LevelPath T.middle) : ℕ :=
  ∑ᶠ a : High T, ∑ᶠ b : Low T, (contacts T (moved T φ a) b).ncard

open Filter Topology

variable {T : TwoLayer C k} {φ ψ : ReorderData.Lower.LevelPath T.middle}
    {R : MatrixRealize.Square (deckGroup p) n}

theorem TransverseMatrix.finite (h : TransverseMatrix T p φ R)
    (a : High T) (b : Low T) : (contacts T (moved T φ a) b).Finite := by
  obtain ⟨lo,hi,l,o,_,rows⟩ := h
  obtain ⟨i,rfl⟩ := hi.surjective a
  obtain ⟨j,rfl⟩ := lo.surjective b
  obtain ⟨_,_,_,_,_,_,count⟩ := rows i
  obtain ⟨_,_,_,_,fin,_⟩ := count j
  exact fin

/-- The endpoint has left the parametrized maps unchanged in the germs
of all contacts that are still present. -/
def FixedAtContacts (T : TwoLayer C k) (φ ψ : ReorderData.Lower.LevelPath T.middle) :=
  ∀ (a : High T) (b : Low T) (x : Surface k), x ∈ contacts T (moved T ψ a) b →
    moved T ψ a =ᶠ[𝓝 x] moved T φ a

theorem FixedAtContacts.subset (fix : FixedAtContacts T φ ψ) (a : High T) (b : Low T) :
    contacts T (moved T ψ a) b ⊆ contacts T (moved T φ a) b := by
  intro x hx
  change T.lower.outgoing.map (moved T φ a x) ∈ b.val.2 '' belt k (d+1-k)
  rw [← (fix a b x hx).eq_of_nhds]
  exact hx

theorem FixedAtContacts.regular (fix : FixedAtContacts T φ ψ)
    (h : TransverseMatrix T p φ R) : NormalRegular T ψ := by
  classical
  intro a b
  obtain ⟨lo,hi,l,o,_,rows⟩ := h
  obtain ⟨i,rfl⟩ := hi.surjective a
  obtain ⟨j,rfl⟩ := lo.surjective b
  obtain ⟨_,_,_,_,_,_,count⟩ := rows i
  obtain ⟨f,read,α,tr,_⟩ := count j
  let : Nonempty (Handle k (d+1-k)) := ⟨(⟨0,by simp⟩,⟨0,by simp⟩)⟩
  let g := fun x => if moved T ψ (hi i) x = moved T φ (hi i) x then f x
    else (Function.invFun (lo j).val.2 (T.lower.outgoing.map (moved T ψ (hi i) x))).1.val
  refine ⟨g,?_,fun x => α ⟨_,fix.subset _ _ x.property⟩,?_⟩
  · intro x r eq
    unfold g
    split
    · rename_i he
      exact read x r (he ▸ eq)
    · have inj := ((LayerRetract.batchMotion T.lower.handles).1.2.1 _ (lo j).property).1.injective
      rw [eq,Function.leftInverse_invFun inj r]
  intro x
  let u := (⟨x.val,fix.subset _ _ x.property⟩ : contacts T (moved T φ (hi i)) (lo j))
  have ev : g =ᶠ[𝓝 x.val] f := by
    filter_upwards [fix _ _ _ x.property] with t ht using ite_eq_left ht
  have cen : Tendsto (α u).e (𝓝 0) (𝓝 x.val) := by
    have hc := (α u).e.continuousAt (α u).mem
    simpa only [ContinuousAt,(α u).center] using hc
  have eq : g ∘ (α u).e =ᶠ[𝓝 0] f ∘ (α u).e := ev.comp_tendsto cen
  exact ⟨(tr u).1.congr_of_eventuallyEq eq,by rw [eq.fderiv_eq]; exact (tr u).2⟩

theorem FixedAtContacts.decrease (fix : FixedAtContacts T φ ψ)
    (h : TransverseMatrix T p φ R) (a : High T) (b : Low T) (x : Surface k)
    (old : x ∈ contacts T (moved T φ a) b) (gone : x ∉ contacts T (moved T ψ a) b) :
    totalContacts T ψ < totalContacts T φ := by
  classical
  let : Finite (High T) := (blocks T.upper).finite_toSet
  let : Finite (Low T) := T.lower.marks.finite_toSet
  let := Fintype.ofFinite (High T)
  let := Fintype.ofFinite (Low T)
  unfold totalContacts
  simp_rw [finsum_eq_sum_of_fintype]
  have le (u : High T) (v : Low T) := Set.ncard_le_ncard (fix.subset u v) (h.finite u v)
  refine Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum (fun v _ => le u v))
    ⟨a,Finset.mem_univ _,Finset.sum_lt_sum (fun v _ => le a v) ⟨b,Finset.mem_univ _,?_⟩⟩
  exact Set.ncard_lt_ncard ⟨fix.subset a b,fun sub => gone (sub old)⟩ (h.finite a b)

open scoped Manifold ContDiff
open ReorderData.Lower

structure LevelModel (N : HandleData.Closed.{0} d) (M : GEO12.Manifold) where
  e : N.X ≃ₜ M
  bd : M.model.boundary M = ∅
  plots : ∀ {n : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    (p : s → N.X) (x : s), charts N.smooth s p x ↔ charts M.presentation s (e ∘ p) x

variable {M : GEO12.Manifold}

theorem LevelModel.path (D : LevelModel N M) (f g : ℝ × M → M)
    (sm : ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ f)
    (bk : ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ g)
    (start : ∀ z, f (0,z) = z)
    (inv : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, g (t,f (t,z)) = z ∧ f (t,g (t,z)) = z) :
    ∃ θ : LevelPath N, ∀ z, D.e (θ.act 1 z) = f (1,D.e z) := by
  let t : ℝ → unitInterval := fun x => ⟨Real.smoothTransition x,
    Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  let F := fun (u : ℝ × M → M) (x : ℝ × N.X) =>
    (x.1,D.e.symm (u ((t x.1).val,D.e x.2)))
  have cont (u : ℝ × M → M) (hu : Continuous u) : Continuous (F u) :=
    continuous_fst.prodMk (D.e.symm.continuous.comp (hu.comp
      (((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous.comp continuous_fst).prodMk
        (D.e.continuous.comp continuous_snd))))
  let E : (ℝ × N.X) ≃ₜ (ℝ × N.X) :=
    ⟨⟨F f,F g,fun x => by simp [F,(inv _ (t x.1).property _).1],
      fun x => by simp [F,(inv _ (t x.1).property _).2]⟩,cont f sm.continuous,cont g bk.continuous⟩
  let P {n : ℕ} := pair (d := n) (ambient (id : ℝ → ℝ)) (charts N.smooth)
  have plot (u : ℝ × M → M) (hu : ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ u)
      {n : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
      (p : s → ℝ × N.X) (x : s) (h : P s p x) : P s (F u ∘ p) x := by
    refine ⟨h.1,(D.plots _ _).mpr ?_⟩
    have time : Atlas.Plot (Prod.fst ∘ p) x := h.1
    have a := LayerPosition.smoothPlot M D.bd u hu (D.e ∘ (Prod.snd ∘ p))
      (t ∘ (Prod.fst ∘ p)) x ((D.plots _ _).mp h.2)
      (time.comp isOpen_univ (mem_univ _) Real.smoothTransition.contDiff.contDiffOn
        (EventuallyEq.refl _ _))
    simpa only [Function.comp_def,F,Homeomorph.apply_symm_apply] using a
  refine ⟨⟨fun r z => (F f (r,z)).2,?_,E,fun _ => rfl,E.isOpenEmbedding,?_⟩,?_⟩
  · funext z
    simp [F,t,Real.smoothTransition.zero_of_nonpos le_rfl,start]
  · intro z n s p x _
    refine ⟨plot f sm p x,fun h => ?_⟩
    have a : P s (E.symm ∘ (E ∘ p)) x := plot g bk _ _ h
    rwa [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] at a
  · intro z
    change D.e (F f (1,z)).2 = _
    simp [F,t,Real.smoothTransition.one_of_one_le le_rfl]

/-- A Whitney removal avoiding the other upper cores and the other belts
strictly decreases the contact count while preserving the entire matrix. -/
theorem removePair [ConnectedSpace D] (hp : regularCover p) (hk : 1 ≤ k)
    (inc : incidenceAt T p R) (mat : TransverseMatrix T p φ R)
    (model : LevelModel T.middle M) (a : High T) (b : Low T)
    {r : ℕ} (A : Belt.Sphere M k) (B : Belt.Sphere M r)
    (cover : ∀ x, model.e (moved T φ a x) ∈ range A.incl)
    (beltEq : ∀ z, model.e z ∈ range B.incl ↔
      T.lower.outgoing.map z ∈ b.val.2 '' belt k (d+1-k))
    (avoid : Set M)
    (upper : ∀ c, c ≠ a → ∀ x, model.e (moved T φ c x) ∈ avoid)
    (lower : ∀ c : Low T, c ≠ b → ∀ z, T.lower.outgoing.map z ∈
      c.val.2 '' belt k (d+1-k) → model.e z ∈ avoid)
    (x : Surface k) (hit : x ∈ contacts T (moved T φ a) b) {y : M}
    (rem : Belt.Removal A B avoid (model.e (moved T φ a x)) y) :
    ∃ ψ, FixedAtContacts T φ ψ ∧ TransverseMatrix T p ψ R ∧ totalContacts T ψ < totalContacts T φ := by
  obtain ⟨f,g,K,ck,dis,_,sm,bk,st,inv,last,out,fix⟩ := LayerRemoval.movePair rem
  obtain ⟨θ,act⟩ := model.path f g sm bk st (fun t ht => (inv t ht).1)
  let ψ := Handles.Position.compose φ θ
  have apply (c : High T) (z : Surface k) :
      model.e (moved T ψ c z) = f (1,model.e (moved T φ c z)) := act _
  have kept (c : High T) (d' : Low T) (z : Surface k)
      (hz : z ∈ contacts T (moved T ψ c) d') : model.e (moved T φ c z) ∉ K := by
    by_cases hc : c = a
    · subst c
      by_cases hd : d' = b
      · subst d'
        obtain ⟨u,hu⟩ := cover z
        have mem := (beltEq _).mpr hz
        rw [apply,← hu] at mem
        rw [← hu]
        obtain ⟨m,l,r⟩ := (last u).mp mem
        exact out u m l r
      have h := lower d' hd _ hz
      have eq := (fix 1 (by simp) _ _ h).mp (apply a z).symm
      rw [eq]
      exact fun hK => disjoint_left.mp dis hK h
    exact fun hK => disjoint_left.mp dis hK (upper c hc z)
  have stable : FixedAtContacts T φ ψ := by
    intro c d' z hz
    have cont : Continuous (moved T φ c) := by
      have actCont : Continuous (φ.act 1) := by
        simpa only [Function.comp_def,φ.eval] using
          continuous_snd.comp (φ.track.continuous.comp
            ((continuous_const (y := (1:ℝ))).prodMk (continuous_id' (X := T.middle.X))))
      exact actCont.comp (Handles.Position.attachCont c.val.1)
    filter_upwards [(model.e.continuous.comp cont).continuousAt
      (ck.isClosed.isOpen_compl.mem_nhds (kept c d' z hz))] with w hw
    exact model.e.injective ((apply c w).trans ((inv 1 (by simp)).2 _ hw))
  refine ⟨ψ,stable,recount T hk hp inc ψ (stable.regular mat),stable.decrease mat a b x hit ?_⟩
  intro h
  have mem := (beltEq _).mpr h
  obtain ⟨u,hu⟩ := cover x
  rw [apply,← hu] at mem
  exact ((last u).mp mem).2.1 hu

open IndexGeometry.GEO12 PositionSpec

theorem movedInjective (a : High T) : Function.Injective (moved T φ a) := by
  intro x y h
  have eq := a.val.1.emb.injective (Handles.Position.actInjective φ 1 h)
  exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1.val) eq))

/-- A transverse minimum has no opposite oriented crossings on the same
lift, whenever the sphere models and the passage identify the handle data.
The excluded family consists only of the *other* upper cores. -/
theorem noCrossings [SimplyConnectedSpace D] (hp : regularCover p) (hk : 2 ≤ k)
    (inc : incidenceAt T p R) (mat : TransverseMatrix T p φ R)
    (least : ∀ ψ, FixedAtContacts T φ ψ → totalContacts T φ ≤ totalContacts T ψ)
    {M U : Manifold} [ConnectedSpace U] (model : LevelModel T.middle M)
    (hd : 5 ≤ M.dim) (bound : k + 3 ≤ M.dim)
    {r t : ℕ} (P : Belt.Passage U M C.W.X k r) (iso : Belt.IsoOnLoops P.incoming)
    (inj : Function.Injective P.upper)
    (proj : ∀ z, P.upper (model.e z) = (T.upper.old ∘ T.lower.afterStrip)
      (T.lower.outgoing.map z))
    (lo : Fin r ≃ Low T)
    (belts : ∀ i z, model.e z ∈ range (P.belts i).incl ↔
      T.lower.outgoing.map z ∈ (lo i).val.2 '' belt k (d+1-k))
    (a : High T) (A : Belt.Sphere M k) (others : Fin t → Belt.Sphere M k)
    (upper : ∀ c, c ≠ a → ∀ x, model.e (moved T φ c x) ∈ Belt.unionOf others)
    (apart : Disjoint (range A.incl) (Belt.unionOf others))
    (reg : ∀ j i x, transverse (others j).domain M (others j).incl (P.belts i).toStratum x)
    (tr : ∀ i x, transverse A.domain M A.incl (P.belts i).toStratum x)
    (i : Fin r) (u : A.domain ≃ₜ Surface k)
    (v : (P.belts i).domain ≃ₜ ↥(belt k (d+1-k)))
    (ha : ∀ z, A.incl z = model.e (moved T φ a (u z)))
    (hb : ∀ z, T.lower.outgoing.map (model.e.symm ((P.belts i).incl z)) =
      (lo i).val.2 (v z).val)
    {y : Surface k → D} {l : Handle k (d+1-k) → D}
    (cy : Continuous y)
    (py : ∀ x, p (y x) = (T.upper.old ∘ T.lower.afterStrip)
      (T.lower.outgoing.map (moved T φ a x)))
    (cl : Continuous l)
    (pl : p ∘ l = (T.upper.old ∘ T.lower.afterStrip) ∘ (lo i).val.2)
    {g : deckGroup p} {x z : Surface k} (ne : x ≠ z)
    (hx : y x ∈ (g.val ∘ l) '' belt k (d+1-k))
    (hz : y z ∈ (g.val ∘ l) '' belt k (d+1-k))
    (o : Orientation M) (s : ℝ)
    (cx : Belt.Crossing o A (P.belts i) (model.e (moved T φ a x)) s)
    (cz : Belt.Crossing o A (P.belts i) (model.e (moved T φ a z)) (-s)) : False := by
  have beltproj (w) : P.upper ((P.belts i).incl w) =
      (T.upper.old ∘ T.lower.afterStrip) ((lo i).val.2 (v w).val) := by
    have q := proj (model.e.symm ((P.belts i).incl w))
    rwa [Homeomorph.apply_symm_apply,hb] at q
  have label := sameLabel hp cy py cl pl hx hz P.upper model.e proj inj A (P.belts i) u v ha beltproj
  have diff := (model.e.injective.comp (movedInjective (φ := φ) a)).ne ne
  have rem := Belt.prove_cancellation P hd hk bound iso o A others apart reg tr i _ _ s diff cx cz label
  have hit : x ∈ contacts T (moved T φ a) (lo i) := by
    obtain ⟨_,w,_,_,_,_,_,hw,_⟩ := cx
    exact (belts i _).mp ⟨w,hw⟩
  have cov (w) : model.e (moved T φ a w) ∈ range A.incl := by
    obtain ⟨q,rfl⟩ := u.surjective w
    exact ⟨q,ha q⟩
  have low (c : Low T) (hc : c ≠ lo i) (w) (hw : T.lower.outgoing.map w ∈
      c.val.2 '' belt k (d+1-k)) : model.e w ∈ Belt.forbidden P i others := by
    obtain ⟨j,rfl⟩ := lo.surjective c
    exact .inr (mem_iUnion₂.mpr ⟨j,fun h => hc (congrArg lo h),(belts j _).mpr hw⟩)
  obtain ⟨ψ,m,_,lt⟩ := removePair hp (by omega) inc mat model a (lo i) A (P.belts i)
    cov (belts i) (Belt.forbidden P i others) (fun c h w => .inl (upper c h w)) low x hit rem
  exact (least ψ m).not_gt lt

end Counts

end IndexGeometry.TOP08.TwoLevel
namespace IndexGeometry.TOP08.TwoLevel
section Counts
open JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
variable {d k n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
  {D : Type} [TopologicalSpace D] {p : D → C.W.X}
open TestSphere.Longitude.Atlas LayerRemoval.SmoothLevel
open Filter Topology TopologicalSpace
open scoped Manifold ContDiff

open SmoothManifolds ModelData in
theorem modelExists (N : HandleData.Closed.{0} d) :
    ∃ M : GEO12.Manifold, M.dim = d ∧ Nonempty (LevelModel N M) := by
  let := N.smooth.topologicalManifold.hausdorff
  let := N.smooth.topologicalManifold.secondCountable
  have cov : AtlasData.IsAtlas (plotAtlas (charts N.smooth) d) := by
    intro x
    obtain ⟨c,hc,m⟩ := N.smooth.smoothStructure.property.1.1 x
    let e := InteriorInverse.ambientChart c
    refine ⟨e.trans (full d).toHomeomorph.symm.toOpenPartialHomeomorph,?_,⟨?_,trivial⟩⟩
    · intro n s f t cf ht
      exact (DGlue.testChart N.smooth hc s f t ht.1.1).trans (and_iff_right cf)
    refine ⟨m,?_⟩
    change (c x).val ∈ interior (ModelData.modelSet d N.kind)
    by_contra hn
    have hh : x ∈ boundary N.smooth := ⟨_,hc,m,(mem_modelFace_iff_not_mem_interior _).mpr hn⟩
    rw [N.closed.2] at hh
    exact hh
  let M := space (atlasSmooth cov)
  let _ : M.model.Boundaryless := inferInstanceAs (full d).Boundaryless
  refine ⟨M,rfl,⟨⟨Homeomorph.refl _,ModelWithCorners.Boundaryless.boundary_eq_empty,?_⟩⟩⟩
  intro m s f x
  exact ⟨fun h => (chartComparison cov f x h.1).mpr h,
    fun h => (chartComparison cov f x h.1).mp h⟩

variable {M : GEO12.Manifold} {q : ℕ}

def central (k q : ℕ) (x : HandleData.Sphere (k+1)) : Wall (k+1) q :=
  (x,⟨0,by simp⟩)

/-- The actual parametrized core of a framed attachment as a smooth
oriented embedded sphere in the chosen level model. -/
theorem coreSphere (m : LevelModel N M) (a : Framing N (k+1) q) :
    ∃ (A : Belt.Sphere M k) (u : A.domain ≃ₜ HandleData.Sphere (k+1)),
      ∀ z, A.incl z = m.e (a.a (central k q (u z))) := by
  let f : unitModel k → M := m.e ∘ a.a ∘ central k q
  have emb : IsEmbedding f :=
    m.e.isEmbedding.comp (a.emb.comp (isEmbedding_graph continuous_const))
  let g : C(unitModel k,M) := ⟨f,emb.continuous⟩
  have test : ∀ x ∈ (univ : Set (unitModel k)), readsPlots g x := by
    intro x _ n s p t _ cp
    refine (chartComparison (sphereAtlas k) p t cp).trans ?_
    refine Iff.trans ?_ (m.plots (a.a ∘ central k q ∘ p) t)
    refine Iff.trans ?_ (a.smooth _ n s (central k q ∘ p) t rfl)
    constructor
    · rintro ⟨U,o,u,v,dv,ev⟩
      exact ⟨U,o,u,fun z => (v z,(0 : V q)),dv.prodMk contDiffOn_const,
        ev.mono fun _ e => Prod.ext e rfl⟩
    rintro ⟨U,o,u,v,dv,ev⟩
    exact ⟨U,o,u,Prod.fst ∘ v,dv.fst,ev.mono fun _ e => congrArg Prod.fst e⟩
  obtain ⟨sm,inj⟩ := (regularPlots g isOpen_univ emb.injective.injOn).mpr test
  have e : GEO12.Embedding (unitModel k) M f :=
    ⟨⟨contMDiffOn_univ.mp sm,fun x => inj x trivial⟩,emb⟩
  let A : Belt.Sphere M k :=
    { domain := unitModel k
      closedFace := ModelWithCorners.Boundaryless.boundary_eq_empty
      incl := f
      embedded := e
      dim := rfl
      sphere := ⟨Homeomorph.setCongr (show {x : V (k+1) | ‖x‖ = 1} =
        Metric.sphere (0 : V (k+1)) 1 by ext; simp)⟩
      inside := by rw [← ModelWithCorners.compl_boundary,m.bd,compl_empty]; exact subset_univ _
      orient := sphereOrientation k }
  exact ⟨A,Homeomorph.refl _,fun _ => rfl⟩

open Metric
def sphereBoundary (k : ℕ) : HandleData.Sphere (k+1) ≃ₜ Surface k where
  toFun x := ⟨⟨x.val,mem_closedBall_zero_iff.mpr x.property.le⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {T : TwoLayer C k} {φ : ReorderData.Lower.LevelPath T.middle}

theorem upperSphere (m : LevelModel T.middle M)
    (φ : ReorderData.Lower.LevelPath T.middle) (a : High T) :
    ∃ (A : Belt.Sphere M k) (u : A.domain ≃ₜ Surface k),
      ∀ z, A.incl z = m.e (moved T φ a (u z)) := by
  obtain ⟨A,u,h⟩ := coreSphere m (PairedUpperGlue.moved φ a.val.1)
  exact ⟨A,u.trans (sphereBoundary k),h⟩

theorem tubeSphere (m : LevelModel N M)
    {r : ℕ} (dim : q + k = d+1) (hq : r+1 = q)
    (F : Handles.Position.Tube N q k) :
    ∃ (B : Belt.Sphere M r) (v : B.domain ≃ₜ ↥(belt k q)),
      ∀ z, ∃ w, m.e.symm (B.incl z) = F.i w ∧ free w = (v z).val := by
  subst q
  obtain ⟨B,u,h⟩ := coreSphere m (show Framing N (r+1) k from ⟨dim,F.i,F.emb,F.plots⟩)
  refine ⟨B,(u.trans (sphereBoundary r)).trans (PairedUpperGlue.beltHomeo r k),fun z =>
    ⟨central r k (u z),?_,rfl⟩⟩
  rw [h]
  exact m.e.symm_apply_apply _

theorem lowerSphere (m : LevelModel T.middle M) (hk : k ≤ d) (b : Low T) :
    ∃ (B : Belt.Sphere M (d-k)) (v : B.domain ≃ₜ ↥(belt k (d+1-k))),
      ∀ z, T.lower.outgoing.map (m.e.symm (B.incl z)) = b.val.2 (v z).val := by
  obtain ⟨F,hF⟩ := Handles.Position.tubeExists T.lower.handles b
  obtain ⟨B,v,h⟩ := tubeSphere (r := d-k) m (by omega) (by omega) F
  refine ⟨B,v,fun z => ?_⟩
  obtain ⟨w,eq,ew⟩ := h z
  rw [eq,hF,ew]

theorem beltImage (m : LevelModel T.middle M) (b : Low T)
    {r : ℕ} (B : Belt.Sphere M r) (v : B.domain ≃ₜ ↥(belt k (d+1-k)))
    (h : ∀ z, T.lower.outgoing.map (m.e.symm (B.incl z)) = b.val.2 (v z).val)
    (z : T.middle.X) :
    m.e z ∈ range B.incl ↔ T.lower.outgoing.map z ∈ b.val.2 '' belt k (d+1-k) := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨_,(v u).property,?_⟩
    rw [← h,hu,Homeomorph.symm_apply_apply]
  rintro ⟨w,hw,ew⟩
  obtain ⟨u,hu⟩ := v.surjective ⟨w,hw⟩
  refine ⟨u,m.e.symm.injective ?_⟩
  apply Subtype.val_injective.comp T.lower.outgoing.embedding.2.1
  change T.lower.outgoing.map _ = T.lower.outgoing.map _
  rw [h,hu,Homeomorph.symm_apply_apply]
  exact ew

section BatchFaces
variable {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y N}
    {f : W.X → Y.X} {ms : List (Mark L Y k q)}

def outside (ms : List (Mark L Y k q)) : Set L.X :=
  {x | ∀ m ∈ ms, x ∈ SurgeryData.complement m.1}

theorem outsideCompact (ms : List (Mark L Y k q)) : CompactSpace (outside ms) := by
  let := L.closed.1
  apply isCompact_iff_compactSpace.mp
  rw [show outside ms = ⋂ m ∈ ms, SurgeryData.complement m.1 from
    Set.ext fun _ => mem_iInter₂.symm]
  apply IsClosed.isCompact
  apply isClosed_iInter
  intro m
  apply isClosed_iInter
  intro _
  exact (Surgery.open_foot m.1).isClosed_compl

theorem faceInj (F : Face W L) : Function.Injective F.map :=
  Subtype.val_injective.comp F.embedding.2.1

theorem faceEmb (F : Face W L) : IsEmbedding F.map := by
  let := L.closed.1
  let := W.smooth.topologicalManifold.hausdorff
  have c : Continuous F.map := continuous_subtype_val.comp
    (continuous_iff_continuousAt.mpr fun x => (F.embedding.1 x).1)
  exact (c.isClosedEmbedding (faceInj F)).isEmbedding

theorem outgoingCover (b : Batch F k q G f ms) (y : N.X) :
    (∃ x ∈ outside ms, G.map y = f (F.map x)) ∨
    ∃ a ∈ ms, ∃ w, G.map y = a.2 (free w) := by
  induction b with
  | start G f hf hG =>
    obtain ⟨x,hx⟩ := (show G.map y ∈ range (f ∘ F.map) by rw [← hG]; exact mem_range_self _)
    exact .inl ⟨x,by simp [outside],hx.symm⟩
  | @add X N H g ls prev Y M G a c step transport apart loc ih =>
    obtain ⟨v,rfl⟩ := step.endMap.quotientMap.surjective y
    cases v with
    | inr w => exact .inr ⟨_,List.mem_cons_self,w,step.newEnd w⟩
    | inl w =>
      rw [Sum.elim_inl,step.oldEnd]
      rcases ih w.val with ⟨x,hx,eq⟩|⟨m,hm,t,eq⟩
      · refine .inl ⟨x,?_,congrArg step.glue.old eq⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl|hm
        · rintro ⟨z,hz,ez⟩
          apply w.property
          exact ⟨z,hz,faceInj H ((congrFun transport z).trans
            ((congrArg (g ∘ F.map) ez).trans eq.symm))⟩
        obtain ⟨m,h,rfl⟩ := List.mem_map.mp hm
        exact hx m h
      exact .inr ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hm),t,congrArg step.glue.old eq⟩

theorem feetDisjoint (b : Batch F k q G f ms)
    {a c : {m // m ∈ ms}} (ne : a ≠ c) :
    Disjoint (range a.val.1.a) (range c.val.1.a) := by
  have mark := (LayerRetract.batchMotion b).1
  let : Std.Symm (fun i j : Mark L Y k q => Disjoint (range i.2) (range j.2)) :=
    ⟨fun _ _ h => h.symm⟩
  have dis := mark.2.2.forall a.property c.property (fun e => ne (Subtype.ext e))
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨z,hz⟩
  apply disjoint_left.mp dis
  · exact ⟨wall x,((mark.2.1 _ a.property).2 _ _ |>.mpr ⟨x,rfl,rfl⟩).symm⟩
  · exact ⟨wall z,((mark.2.1 _ c.property).2 _ _ |>.mpr ⟨z,congrArg F.map hz,rfl⟩).symm⟩

theorem rimOutside (b : Batch F k q G f ms) (a : {m // m ∈ ms}) (z : Rim k q) :
    a.val.1.a (rim z) ∈ outside ms := by
  rintro m hm ⟨w,hw,eq⟩
  by_cases e : (⟨m,hm⟩ : {m // m ∈ ms}) = a
  · subst a
    have h : w = rim z := m.1.emb.injective eq
    rw [h] at hw
    exact (ne_of_lt (show ‖z.2.val‖ < 1 from hw)) z.2.property
  exact disjoint_left.mp (feetDisjoint b e) ⟨w,eq⟩ (mem_range_self _)

open Belt

def angle {k : ℕ} (x : UnitDir k) : HandleData.Sphere k :=
  ⟨x.val,mem_sphere_zero_iff_norm.mp x.property⟩

def radius {q : ℕ} (x : BallD q) : Disk q :=
  ⟨x.val,mem_closedBall_zero_iff.mp x.property⟩

def footPoint (lo : Fin n ≃ {m // m ∈ ms}) (p : (Fin n × UnitDir k) × BallD q) : L.X :=
  (lo p.1.1).val.1.a (angle p.1.2,radius p.2)

def corner (b : Batch F k q G f ms) (lo : Fin n ≃ {m // m ∈ ms})
    (z : Angles n k q) : outside ms :=
  ⟨_,rimOutside b (lo z.1) (angle z.2.1,angle z.2.2)⟩

theorem footContinuous (lo : Fin n ≃ {m // m ∈ ms}) : Continuous (footPoint lo) := by
  have c : Continuous (fun z : Fin n × Wall k q => (lo z.1).val.1.a z.2) :=
    continuous_prod_of_discrete_left.mpr fun i => (lo i).val.1.emb.continuous
  exact c.comp (show Continuous (fun p : (Fin n × UnitDir k) × BallD q =>
    (p.1.1,angle p.1.2,radius p.2)) by unfold angle radius; fun_prop)

theorem footInjective (b : Batch F k q G f ms) (lo : Fin n ≃ {m // m ∈ ms}) :
    Function.Injective (footPoint lo) := by
  rintro ⟨⟨i,x⟩,y⟩ ⟨⟨j,u⟩,v⟩ eq
  have same : i = j := by
    by_contra ne
    exact disjoint_left.mp (feetDisjoint b (lo.injective.ne ne))
      (mem_range_self (angle x,radius y)) ⟨(angle u,radius v),eq.symm⟩
  subst j
  have e := (lo i).val.1.emb.injective eq
  exact Prod.ext (Prod.ext rfl (Subtype.ext (congrArg (fun z => z.1.val) e)))
    (Subtype.ext (congrArg (fun z => z.2.val) e))

theorem footCover (lo : Fin n ≃ {m // m ∈ ms}) (x : L.X) :
    x ∈ outside ms ∨ x ∈ range (footPoint lo) := by
  by_cases h : x ∈ outside ms
  · exact .inl h
  change ¬ ∀ m ∈ ms, x ∈ SurgeryData.complement m.1 at h
  push Not at h
  obtain ⟨m,hm,hx⟩ := h
  obtain ⟨⟨u,v⟩,_,eq⟩ := not_not.mp hx
  obtain ⟨i,hi⟩ := lo.surjective ⟨m,hm⟩
  right
  refine ⟨((i,⟨u.val,mem_sphere_zero_iff_norm.mpr u.property⟩),
    ⟨v.val,mem_closedBall_zero_iff.mpr v.property⟩),?_⟩
  unfold footPoint
  simp only [hi]
  exact eq

theorem footMeet (b : Batch F k q G f ms) (lo : Fin n ≃ {m // m ∈ ms})
    (e : outside ms) (p : (Fin n × UnitDir k) × BallD q) :
    e.val = footPoint lo p ↔
      ∃ z, e = corner b lo z ∧ p = ((z.1,z.2.1),pointD z.2.2) := by
  constructor
  · intro eq
    have he : ‖p.2.val‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.2.property)
      (le_of_not_gt fun lt => e.property _ (lo p.1.1).property
        ⟨(angle p.1.2,radius p.2),lt,eq.symm⟩)
    exact ⟨(p.1.1,p.1.2,⟨p.2.val,mem_sphere_zero_iff_norm.mpr he⟩),Subtype.ext eq,rfl⟩
  rintro ⟨z,rfl,rfl⟩
  rfl

def keepMap (b : Batch F k q G f ms) : outside ms → N.X :=
  fun x => (ReorderData.Upper.oldSurvives b x.val x.property).choose

theorem keepEq (b : Batch F k q G f ms) (x : outside ms) :
    G.map (keepMap b x) = f (F.map x.val) :=
  (ReorderData.Upper.oldSurvives b x.val x.property).choose_spec

theorem keepContinuous (b : Batch F k q G f ms) : Continuous (keepMap b) := by
  apply (faceEmb G).isInducing.continuous_iff.mpr
  rw [show G.map ∘ keepMap b = f ∘ F.map ∘ Subtype.val from funext (keepEq b)]
  exact (LayerRetract.batchMotion b).1.1.continuous.comp
    ((faceEmb F).continuous.comp continuous_subtype_val)

theorem keepInjective (b : Batch F k q G f ms) : Function.Injective (keepMap b) := by
  intro x y h
  exact Subtype.ext (faceInj F ((LayerRetract.batchMotion b).1.1.injective
    ((keepEq b x).symm.trans ((congrArg G.map h).trans (keepEq b y)))))

def freePoint (b : Batch F k q G f ms) (lo : Fin n ≃ {m // m ∈ ms})
    (p : (Fin n × UnitDir q) × BallD k) : N.X :=
  (Handles.Position.tubeExists b (lo p.1.1)).choose.i (angle p.1.2,radius p.2)

theorem freeEq (b : Batch F k q G f ms) (lo : Fin n ≃ {m // m ∈ ms})
    (p : (Fin n × UnitDir q) × BallD k) :
    G.map (freePoint b lo p) = (lo p.1.1).val.2 (free (angle p.1.2,radius p.2)) :=
  (Handles.Position.tubeExists b (lo p.1.1)).choose_spec _

theorem freeContinuous (b : Batch F k q G f ms) (lo : Fin n ≃ {m // m ∈ ms}) :
    Continuous (freePoint b lo) := by
  have c : Continuous (fun z : Fin n × Wall q k =>
      (Handles.Position.tubeExists b (lo z.1)).choose.i z.2) :=
    continuous_prod_of_discrete_left.mpr fun i =>
      (Handles.Position.tubeExists b (lo i)).choose.emb.continuous
  exact c.comp (show Continuous (fun p : (Fin n × UnitDir q) × BallD k =>
    (p.1.1,angle p.1.2,radius p.2)) by unfold angle radius; fun_prop)

theorem blockDisjoint (b : Batch F k q G f ms)
    {a c : {m // m ∈ ms}} (ne : a ≠ c) :
    Disjoint (range a.val.2) (range c.val.2) := by
  let : Std.Symm (fun i j : Mark L Y k q => Disjoint (range i.2) (range j.2)) :=
    ⟨fun _ _ h => h.symm⟩
  exact (LayerRetract.batchMotion b).1.2.2.forall a.property c.property
    (fun e => ne (Subtype.ext e))

theorem freeInjective (b : Batch F k q G f ms) (lo : Fin n ≃ {m // m ∈ ms}) :
    Function.Injective (freePoint b lo) := by
  rintro ⟨⟨i,x⟩,y⟩ ⟨⟨j,u⟩,v⟩ eq
  have same : i = j := by
    by_contra ne
    have h := congrArg G.map eq
    rw [freeEq,freeEq] at h
    exact disjoint_left.mp (blockDisjoint b (lo.injective.ne ne))
      (mem_range_self (free (angle x,radius y))) ⟨free (angle u,radius v),h.symm⟩
  subst j
  have e := (Handles.Position.tubeExists b (lo i)).choose.emb.injective eq
  exact Prod.ext (Prod.ext rfl (Subtype.ext (congrArg (fun z => z.1.val) e)))
    (Subtype.ext (congrArg (fun z => z.2.val) e))

theorem freeCover (b : Batch F k q G f ms) (lo : Fin n ≃ {m // m ∈ ms}) (y : N.X) :
    y ∈ range (keepMap b) ∨ y ∈ range (freePoint b lo) := by
  rcases outgoingCover b y with ⟨x,hx,e⟩|⟨a,ha,⟨u,v⟩,e⟩
  · exact .inl ⟨⟨x,hx⟩,faceInj G ((keepEq b _).trans e.symm)⟩
  obtain ⟨i,hi⟩ := lo.surjective ⟨a,ha⟩
  right
  refine ⟨((i,⟨u.val,mem_sphere_zero_iff_norm.mpr u.property⟩),
    ⟨v.val,mem_closedBall_zero_iff.mpr v.property⟩),faceInj G ?_⟩
  rw [freeEq,e]
  simp only [hi]
  rfl

theorem freeMeet (b : Batch F k q G f ms) (lo : Fin n ≃ {m // m ∈ ms})
    (e : outside ms) (p : (Fin n × UnitDir q) × BallD k) :
    keepMap b e = freePoint b lo p ↔
      ∃ z, e = corner b lo z ∧ p = ((z.1,z.2.2),pointD z.2.1) := by
  rw [← (faceInj G).eq_iff,keepEq,freeEq,
    ((LayerRetract.batchMotion b).1.2.1 _ (lo p.1.1).property).2]
  constructor
  · rintro ⟨⟨x,y⟩,hx,hw⟩
    let u : UnitDir k := ⟨x.val,mem_sphere_zero_iff_norm.mpr x.property⟩
    refine ⟨(p.1.1,u,p.1.2),Subtype.ext ((faceInj F hx).symm.trans ?_),
      Prod.ext rfl (Subtype.ext (congrArg (fun z => z.1.val) hw.symm))⟩
    exact congrArg (lo p.1.1).val.1.a (Prod.ext rfl (congrArg (fun p : Handle k q => p.2) hw))
  rintro ⟨z,rfl,rfl⟩
  exact ⟨rim (angle z.2.1,angle z.2.2),rfl,rfl⟩

end BatchFaces
end Counts
end IndexGeometry.TOP08.TwoLevel
namespace IndexGeometry.TOP08.TwoLevel
section Counts
open JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
variable {d k n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
  {D : Type} [TopologicalSpace D] {p : D → C.W.X}
open TestSphere.Longitude.Atlas LayerRemoval.SmoothLevel
open Filter Topology TopologicalSpace
open scoped Manifold ContDiff
section BatchFaces
variable {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y N}
    {f : W.X → Y.X} {ms : List (Mark L Y k q)}
open Belt
variable {M : GEO12.Manifold} {q : ℕ}

variable {U : GEO12.Manifold}

theorem oldFaces {hs : List (Mark L Y (k+1) q)} (b : Batch F (k+1) q G f hs)
    (lo : Fin n ≃ {m // m ∈ hs}) (m : LevelModel L U) :
    ∃ (A : Fin n → Belt.Sphere U k)
      (D : FaceData U (outside hs) (Fin n × UnitDir (k+1)) (Angles n (k+1) q) q
        (corner b lo) (fun z => ((z.1,z.2.1),z.2.2)) (unionOf A)),
      (∀ x, D.keep x = m.e x.val) ∧ ∀ p, D.face p = m.e (footPoint lo p) := by
  choose A u ha using fun i => coreSphere m (lo i).val.1
  refine ⟨A,⟨⟨m.e ∘ Subtype.val,m.e.continuous.comp continuous_subtype_val⟩,
    ⟨m.e ∘ footPoint lo,m.e.continuous.comp (footContinuous lo)⟩,
    m.e.injective.comp Subtype.val_injective,m.e.injective.comp (footInjective b lo),
    ?_,?_,?_⟩,fun _ => rfl,fun _ => rfl⟩
  · intro z
    obtain ⟨x,rfl⟩ := m.e.surjective z
    rcases footCover lo x with h|⟨p,rfl⟩
    · exact .inl ⟨⟨x,h⟩,rfl⟩
    · exact .inr ⟨p,rfl⟩
  · intro e p
    exact m.e.injective.eq_iff.trans (footMeet b lo e p)
  ext z
  constructor
  · intro h
    obtain ⟨i,w,rfl⟩ := mem_iUnion.mp h
    exact ⟨(i,⟨(u i w).val,mem_sphere_zero_iff_norm.mpr (u i w).property⟩),(ha i w).symm⟩
  rintro ⟨⟨i,v⟩,rfl⟩
  obtain ⟨w,hw⟩ := (u i).surjective (angle v)
  exact mem_iUnion.mpr ⟨i,w,(ha i w).trans (by rw [hw]; rfl)⟩

theorem higherCenter (T : TwoLayer C k) (lo : Fin n ≃ Low T) (m : LevelModel T.middle M)
    (B : Fin n → Belt.Sphere M (M.dim-k))
    (v : ∀ i, (B i).domain ≃ₜ ↥(belt k (d+1-k)))
    (h : ∀ i z, T.lower.outgoing.map (m.e.symm ((B i).incl z)) = (lo i).val.2 (v i z).val) :
    unionOf B = range (fun a => m.e (freePoint T.lower.handles lo (a,originD k))) := by
  let b := T.lower.handles
  apply Set.ext
  intro z
  obtain ⟨x,rfl⟩ := m.e.surjective z
  constructor
  · intro h'
    obtain ⟨i,hi⟩ := mem_iUnion.mp h'
    obtain ⟨w,hw,ew⟩ := (beltImage m (lo i) (B i) (v i) (h i) x).mp hi
    let u : UnitDir (d+1-k) := ⟨w.2.val,mem_sphere_zero_iff_norm.mpr hw.2⟩
    refine ⟨(i,u),?_⟩
    apply congrArg m.e
    apply faceInj T.lower.outgoing
    change T.lower.outgoing.map (freePoint b lo ((i,u),originD k)) = _
    rw [freeEq,← ew]
    exact congrArg (lo i).val.2 (Prod.ext (Subtype.ext hw.1.symm) rfl)
  rintro ⟨⟨i,u⟩,eq⟩
  refine mem_iUnion.mpr ⟨i,(beltImage m (lo i) (B i) (v i) (h i) x).mpr ?_⟩
  have ex : freePoint b lo ((i,u),originD k) = x := m.e.injective eq
  rw [← ex,freeEq]
  exact ⟨free (angle u,radius (originD k)),⟨rfl,(angle u).property⟩,rfl⟩

theorem higherFaces (T : TwoLayer C k) (lo : Fin n ≃ Low T) (m : LevelModel T.middle M)
    (dm : M.dim = d) (hk : k ≤ d) :
    ∃ (B : Fin n → Belt.Sphere M (M.dim-k))
      (D : FaceData M (outside T.lower.marks) (Fin n × UnitDir (d+1-k))
        (Angles n k (d+1-k)) k (corner T.lower.handles lo)
        (fun z => ((z.1,z.2.2),z.2.1)) (unionOf B)),
      (∀ x, D.keep x = m.e (keepMap T.lower.handles x)) ∧
      (∀ p, D.face p = m.e (freePoint T.lower.handles lo p)) ∧
      ∃ v : ∀ i, (B i).domain ≃ₜ ↥(belt k (d+1-k)),
        ∀ i z, T.lower.outgoing.map (m.e.symm ((B i).incl z)) = (lo i).val.2 (v i z).val := by
  have each (i : Fin n) : ∃ (B : Belt.Sphere M (M.dim-k)) (v : B.domain ≃ₜ ↥(belt k (d+1-k))),
      ∀ z, T.lower.outgoing.map (m.e.symm (B.incl z)) = (lo i).val.2 (v z).val := by
    rw [dm]
    exact lowerSphere m hk (lo i)
  choose B v h using each
  let b := T.lower.handles
  refine ⟨B,⟨⟨m.e ∘ keepMap b,m.e.continuous.comp (keepContinuous b)⟩,
    ⟨m.e ∘ freePoint b lo,m.e.continuous.comp (freeContinuous b lo)⟩,
    m.e.injective.comp (keepInjective b),m.e.injective.comp (freeInjective b lo),
    ?_,?_,?_⟩,fun _ => rfl,fun _ => rfl,v,h⟩
  · intro z
    obtain ⟨x,rfl⟩ := m.e.surjective z
    rcases freeCover b lo x with ⟨p,rfl⟩|⟨p,rfl⟩
    · exact .inl ⟨p,rfl⟩
    · exact .inr ⟨p,rfl⟩
  · intro e p
    exact m.e.injective.eq_iff.trans (freeMeet b lo e p)
  exact higherCenter T lo m B v h

end BatchFaces

open Belt
variable {U M : GEO12.Manifold}

/-- Compare the upper end of the initial cylinder with the actual
incoming marking, even when the two parametrizations are independent. -/
theorem cylinderTop (T : TwoLayer C k) :
    ∃ h : T.initialLevel.X ≃ₜ L.X,
      ∀ x, T.cylinder.j (h x,1) = T.initial.outgoing.map x := by
  let t := fun x => T.cylinder.j (x,1)
  have et : IsEmbedding t := T.cylinder.product.1.1.isEmbedding.comp
    (isEmbedding_graph continuous_const)
  let h := (faceEmb T.initial.outgoing).toHomeomorph.trans
    ((Homeomorph.setCongr T.cylinder.top.symm).trans et.toHomeomorph.symm)
  refine ⟨h,fun x => ?_⟩
  exact congrArg Subtype.val (et.toHomeomorph.apply_symm_apply
    ((Homeomorph.setCongr T.cylinder.top.symm) ((faceEmb T.initial.outgoing).toHomeomorph x)))

theorem incomingModel [ConnectedSpace L.X] (T : TwoLayer C k)
    (hc : SurgeryData.IsHCobordism C) (u : LevelModel T.initialLevel U) :
    ConnectedSpace U ∧ ∃ (top incoming : C(U,C.W.X)), IsoOnLoops incoming ∧
      Nonempty (top.Homotopy incoming) ∧ ∀ x, top (u.e x) =
        T.upper.old (T.lower.old (T.initial.outgoing.map x)) := by
  obtain ⟨h,eh⟩ := cylinderTop T
  let e := u.e.symm.trans h
  obtain ⟨i,hi⟩ := hc.1
  let t := T.upper.old ∘ T.lower.old
  have ct : Continuous t := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.continuous.comp
    (LayerRetract.layerMotion T.lower (.inl T.initial.compact)).1.1.continuous
  let top : C(U,C.W.X) := ⟨t ∘ T.initial.outgoing.map ∘ u.e.symm,
    ct.comp ((faceEmb _).continuous.comp u.e.symm.continuous)⟩
  refine ⟨LayerRemoval.connected e.symm.toHomotopyEquiv,top,
    (e.toHomotopyEquiv.trans i).toFun,equivalence_loops _,⟨?_⟩,fun x => ?_⟩
  · refine ⟨⟨fun z => t (T.cylinder.j (e z.2,unitInterval.symm z.1)),ct.comp
      (T.cylinder.product.1.1.continuous.comp ((e.continuous.comp continuous_snd).prodMk
        (unitInterval.continuous_symm.comp continuous_fst)))⟩,fun x => ?_,fun x => ?_⟩
    · change t (T.cylinder.j (h (u.e.symm x),unitInterval.symm 0)) = _
      rw [unitInterval.symm_zero,eh]
      rfl
    · change t (T.cylinder.j (e x,unitInterval.symm 1)) = i.toFun (e x)
      rw [unitInterval.symm_one,T.cylinder.base,hi]
      exact (congrArg T.upper.old (congrFun T.lowerBase (e x))).trans (congrFun T.upperBase (e x))
  · change t (T.initial.outgoing.map (u.e.symm (u.e x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl

theorem passage [ConnectedSpace L.X] (T : TwoLayer C 2)
    (hc : SurgeryData.IsHCobordism C) (hd : 5 ≤ d)
    (u : LevelModel T.initialLevel U) (du : U.dim = d)
    (m : LevelModel T.middle M) (dm : M.dim = d) (lo : Fin n ≃ Low T) :
    ConnectedSpace U ∧ ∃ P : Passage U M C.W.X 2 n,
      IsoOnLoops P.incoming ∧ Function.Injective P.upper ∧
      (∀ z, P.upper (m.e z) =
        (T.upper.old ∘ T.lower.afterStrip) (T.lower.outgoing.map z)) ∧
      ∃ v : ∀ i, (P.belts i).domain ≃ₜ ↥(belt 2 (d+1-2)),
        ∀ i z, T.lower.outgoing.map (m.e.symm ((P.belts i).incl z)) =
          (lo i).val.2 (v i z).val := by
  obtain ⟨con,top,inc,iso,⟨cyl⟩,etop⟩ := incomingModel T hc u
  obtain ⟨A,old,ok,oface⟩ := oldFaces (k := 1) T.lower.handles lo u
  obtain ⟨B,new,nk,nface,v,hv⟩ := higherFaces T lo m dm (by omega)
  have apart : Pairwise fun i j => Disjoint (range (B i).incl) (range (B j).incl) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
    apply disjoint_left.mp (blockDisjoint T.lower.handles (lo.injective.ne ne))
    · exact ⟨_,(hv i x).symm⟩
    · exact ⟨_,(hv j y).symm.trans
        (congrArg (T.lower.outgoing.map ∘ m.e.symm) eq)⟩
  let J := T.upper.old ∘ T.lower.afterStrip
  have emb : IsEmbedding J :=
    (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding.comp
      (MatrixPairedTrace.Access.stripEmbedding T.lower)
  let cut : C(M,C.W.X) := ⟨J ∘ T.lower.outgoing.map ∘ m.e.symm,emb.continuous.comp
    ((faceEmb _).continuous.comp m.e.symm.continuous)⟩
  have ceq (x) : cut (m.e x) = J (T.lower.outgoing.map x) := by
    change J (T.lower.outgoing.map (m.e.symm (m.e x))) = _
    rw [Homeomorph.symm_apply_apply]
  have mark := (LayerRetract.batchMotion T.lower.handles).1
  let block : C(Fin n × BallD 2 × BallD (d+1-2),C.W.X) :=
    ⟨fun z => J ((lo z.1).val.2 (radius z.2.1,radius z.2.2)),
      continuous_prod_of_discrete_left.mpr fun i => emb.continuous.comp
        ((mark.2.1 _ (lo i).property).1.continuous.comp
          (show Continuous (fun p : BallD 2 × BallD (d+1-2) => (radius p.1,radius p.2)) by
            unfold radius; fun_prop))⟩
  have unchanged (x) : cut (new.keep x) = top (old.keep x) := by
    rw [nk,ceq,keepEq,ok,etop]
    rfl
  have attach (i a b) : top (old.face ((i,a),b)) = block (i,pointD a,b) := by
    rw [oface,etop]
    exact congrArg J (((mark.2.1 _ (lo i).property).2 _ _).mpr
      ⟨(angle a,radius b),rfl,rfl⟩)
  have freeSide (i a b) : cut (new.face ((i,b),a)) = block (i,a,pointD b) := by
    rw [nface,ceq,freeEq]
    rfl
  let layer : Belt.Layer U M C.W.X (outside T.lower.marks) 2 n (d+1-2) :=
    ⟨du.trans dm.symm,by omega,A,B,apart,corner T.lower.handles lo,old,new,inc,cut,top,cut,
      cyl,.refl _,block,unchanged,attach,freeSide⟩
  let := outsideCompact T.lower.marks
  obtain ⟨P,_,hb,hi,hu⟩ := prove_layerPassage layer (by decide) (by omega)
  change P.belts = B at hb
  change P.incoming = inc at hi
  change P.upper = cut at hu
  refine ⟨con,P,hi.symm ▸ iso,?_,?_,?_⟩
  · rw [hu]
    exact emb.injective.comp ((faceInj T.lower.outgoing).comp m.e.symm.injective)
  · rw [hu]
    exact ceq
  · rw [hb]
    exact ⟨v,hv⟩

theorem separateUpper {T : TwoLayer C k} (φ : ReorderData.Lower.LevelPath T.middle)
    {a c : High T} (ne : a ≠ c) :
    Disjoint (range (moved T φ a)) (range (moved T φ c)) := by
  have mark := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1
  let : Std.Symm (fun i j : Mark T.middle C.W (k+1) (d-k) =>
    Disjoint (range i.2) (range j.2)) := ⟨fun _ _ h => h.symm⟩
  have dis := mark.2.2.forall a.property c.property (fun e => ne (Subtype.ext e))
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨z,hz⟩
  let p := central k (d-k) ((sphereBoundary k).symm x)
  let q := central k (d-k) ((sphereBoundary k).symm z)
  have eq : c.val.1.a q = a.val.1.a p := Handles.Position.actInjective φ 1 hz
  have old : T.upper.old (T.intermediate.outgoing.map (a.val.1.a p)) ∈ range a.val.2 :=
    ⟨wall p,((mark.2.1 _ a.property).2 _ _ |>.mpr ⟨p,rfl,rfl⟩).symm⟩
  exact disjoint_left.mp dis old ⟨wall q,
    ((mark.2.1 _ c.property).2 _ _ |>.mpr ⟨q,congrArg T.intermediate.outgoing.map eq,rfl⟩).symm⟩

theorem otherSpheres {T : TwoLayer C k} (m : LevelModel T.middle M)
    (φ : ReorderData.Lower.LevelPath T.middle) (a : High T)
    (A : High T → Belt.Sphere M k) (u : ∀ c, (A c).domain ≃ₜ Surface k)
    (ha : ∀ c z, (A c).incl z = m.e (moved T φ c (u c z))) :
    ∃ (t : ℕ) (j : Fin t ≃ {c : High T // c ≠ a}),
      (∀ c, c ≠ a → ∀ x, m.e (moved T φ c x) ∈ unionOf (fun i => A (j i).val)) ∧
      Disjoint (range (A a).incl) (unionOf (fun i => A (j i).val)) := by
  classical
  let : Finite (High T) := (blocks T.upper).finite_toSet
  let J := {c : High T // c ≠ a}
  let := Fintype.ofFinite J
  let j := (Fintype.equivFin J).symm
  refine ⟨_,j,?_,?_⟩
  · intro c ne x
    obtain ⟨i,hi⟩ := j.surjective ⟨c,ne⟩
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change m.e (moved T φ c x) ∈ range (A (j i).val).incl
    rw [hi]
    obtain ⟨z,rfl⟩ := (u c).surjective x
    exact ⟨z,ha c z⟩
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ hit
  obtain ⟨i,y,eq⟩ := mem_iUnion.mp hit
  change (A (j i).val).incl y = _ at eq
  rw [ha,ha] at eq
  exact disjoint_left.mp (separateUpper φ (j i).property)
    (mem_range_self _) ⟨_,(m.e.injective eq).symm⟩

end Counts
end IndexGeometry.TOP08.TwoLevel

namespace IndexGeometry.TOP08.TwoLevel
section Smooth
open JointTopology CategoryTheory HomologicalComplex Set Filter Topology
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec P202Specs.Topology
open JointTopology.LocalDegree
open Handles.Position (tubeExists)
open ReorderData.Lower (LevelPath)
open scoped Manifold ContDiff
open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
open private IndexGeometry.TOP08.IsolatedReattachment.normalSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.IsolatedReattachment

variable {d n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
  {D : Type} [TopologicalSpace D] {p : D → C.W.X} {T : TwoLayer C 2}
  {φ ψ : LevelPath T.middle}

/-- Regularity witnessed by a smooth disk in the sphere. The disk need
not be fixed once and for all or shared by different contacts. -/
def SmoothPosition (T : TwoLayer C 2) (φ : LevelPath T.middle) : Prop :=
  ∀ (a : High T) (b : Low T), ∃ f, BeltSignSpec.reads T (moved T φ a) b f ∧
    ∀ x ∈ contacts T (moved T φ a) b, PairedUpperGlue.regularAt x f

theorem smoothStart (lo : Fin n ≃ Low T) (hi : Fin n ≃ High T) :
    ∃ φ, SmoothPosition T φ := by
  obtain ⟨φ,R,hr,sur⟩ := PairedUpperGlue.position T.lower lo (fun i => (hi i).val.1)
  refine ⟨φ,fun a b => ?_⟩
  obtain ⟨i,rfl⟩ := hi.surjective a
  obtain ⟨j,rfl⟩ := lo.surjective b
  exact ⟨R j ∘ moved T φ (hi i),fun x => hr j _,sur i j⟩

theorem SmoothPosition.preserve (reg : SmoothPosition T φ) (fix : FixedAtContacts T φ ψ) :
    SmoothPosition T ψ := by
  classical
  intro a b
  obtain ⟨f,read,df⟩ := reg a b
  let : Nonempty (Handle 2 (d+1-2)) := ⟨(⟨0,by simp⟩,⟨0,by simp⟩)⟩
  let g := fun x => if moved T ψ a x = moved T φ a x then f x
    else (Function.invFun b.val.2 (T.lower.outgoing.map (moved T ψ a x))).1.val
  refine ⟨g,?_,fun x hx => ?_⟩
  · intro x r eq
    unfold g
    split
    · rename_i he
      exact read x r (he ▸ eq)
    · have inj := ((LayerRetract.batchMotion T.lower.handles).1.2.1 _ b.property).1.injective
      rw [eq,Function.leftInverse_invFun inj r]
  obtain ⟨u,t,rfl,hu,sur⟩ := df x (fix.subset _ _ hx)
  have cu : Continuous u := (PairedSignSpec.round 2).isEmbedding.isInducing.continuous_iff.mpr hu.continuous
  have ev : g =ᶠ[𝓝 (u t)] f := by
    filter_upwards [fix _ _ _ hx] with y hy using ite_eq_left hy
  refine ⟨u,t,rfl,hu,?_⟩
  rw [(ev.comp_tendsto (cu.tendsto t)).fderiv_eq]
  exact sur

theorem continuousMoved (a : High T) : Continuous (moved T φ a) :=
  Handles.Position.attachCont (PairedUpperGlue.moved φ a.val.1)

theorem readDifferentiable (a : High T) (b : Low T) {x : Surface 2}
    (hx : x ∈ contacts T (moved T φ a) b)
    {f} (hf : BeltSignSpec.reads T (moved T φ a) b f) :
    ContMDiffAt 𝓘(ℝ,E 2) 𝓘(ℝ,E 2) 1 (f ∘ (PairedSignSpec.round 2).symm) (PairedSignSpec.round 2 x) := by
  obtain ⟨H,hH⟩ := tubeExists T.lower.handles b
  obtain ⟨q,hq⟩ := PairedCrossSigns.sphereParamAt x
  let t := q.p.symm x
  have e : q.p t = x := q.p.right_inv hq
  have hx' := (BeltSignComparison.onBelt T b H hH _ hx).1
  have good : Handles.Position.Good q.p.symm := by
    refine ⟨q.full,?_⟩
    let : Fact (Module.finrank ℝ (V (2+1)) = 2 + 1) := ⟨by simp [V]⟩
    exact contMDiff_iff_contDiff.mp ((contMDiff_coe_sphere (E := V 3) (n := 2)).comp q.sm)
  have d : ContDiffAt ℝ 1 ((H.proj ∘ moved T φ a) ∘ q.p) t :=
    H.diff (PairedUpperGlue.moved φ a.val.1) q.p.symm good t
      (show moved T φ a (q.p t) ∈ H.region from e.symm ▸ hx')
  have inv := q.inv t
  rw [e] at inv
  have ht : (q.p.symm ∘ (PairedSignSpec.round 2).symm) (PairedSignSpec.round 2 x) = t := by simp [t]
  have df := (contMDiffAt_iff_contDiffAt.mpr d).comp_of_eq
    (inv.of_le (by simp)) ht
  have eq := BeltSignComparison.nearBelt T b H hH (moved T φ a) (continuousMoved a) hx hf
  have tend : Tendsto (PairedSignSpec.round 2).symm (𝓝 (PairedSignSpec.round 2 x)) (𝓝 x) := by
    simpa using (PairedSignSpec.round 2).symm.continuous.tendsto (PairedSignSpec.round 2 x)
  apply df.congr_of_eventuallyEq
  filter_upwards [tend.eventually eq,tend.eventually (q.p.open_target.eventually_mem hq)] with z hz h
  exact hz.trans (congrArg (H.proj ∘ moved T φ a) (q.p.right_inv h).symm)

theorem readRegular (a : High T) (b : Low T) {x : Surface 2}
    (hx : x ∈ contacts T (moved T φ a) b)
    {f} (hf : BeltSignSpec.reads T (moved T φ a) b f)
    (reg : PairedUpperGlue.regularAt x f) : BeltSignSpec.regular f x := by
  obtain ⟨g,t,rfl,hg,sur⟩ := reg
  have df := readDifferentiable a b hx hf
  refine ⟨df,fun v => ?_⟩
  have chain := mfderiv_comp t (df.mdifferentiableAt one_ne_zero)
    ((hg t).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,show (f ∘ (PairedSignSpec.round 2).symm) ∘ (PairedSignSpec.round 2 ∘ g) = f ∘ g from
    funext fun _ => congrArg f ((PairedSignSpec.round 2).symm_apply_apply _)] at chain
  obtain ⟨z,hz⟩ := sur v
  exact ⟨mfderiv 𝓘(ℝ,V 2) 𝓘(ℝ,V 2) (PairedSignSpec.round 2 ∘ g) t z,
    (DFunLike.congr_fun chain z).symm.trans hz⟩

/-- Apply the plot comparison of the ordinary sphere chart to a smooth
test disk. This lets us use any centered chart for reattachment. -/
theorem chartAlong (c : Crossing.Coordinates 2) (hc : Crossing.Chart c)
    (g : E 2 → Surface 2) (t : E 2)
    (dg : ContMDiff 𝓘(ℝ,E 2) 𝓘(ℝ,E 2) ∞ (PairedSignSpec.round 2 ∘ g))
    (mem : (sphereBoundary 2).symm (g t) ∈ c.source) :
    ContDiffAt ℝ ∞ (c ∘ (sphereBoundary 2).symm ∘ g) t := by
  let : Fact (Module.finrank ℝ (V (2+1)) = 2 + 1) := ⟨by simp [V]⟩
  have smooth : ContDiff ℝ ∞ (fun z => (g z).val.val) :=
    contMDiff_iff_contDiff.mp ((contMDiff_coe_sphere (E := V 3) (n := 2)).comp dg)
  let J := EuclideanSpace.equiv (Fin 2) ℝ
  let S := (univ : Set (Fin 2 → ℝ))
  let z : S := ⟨J t,trivial⟩
  let p : S → HandleData.Sphere 3 := fun x => (sphereBoundary 2).symm (g (J.symm x.val))
  have cp : Continuous p := IsInducing.subtypeVal.continuous_iff.mpr
    (smooth.continuous.comp (J.symm.continuous.comp continuous_subtype_val))
  have em : p z ∈ c.source := by
    change (sphereBoundary 2).symm (g (J.symm (J t))) ∈ _
    rwa [J.symm_apply_apply]
  obtain ⟨U,o,m,v,dv,ev⟩ := (hc.2 p z cp.continuousAt em).mp
    ⟨univ,isOpen_univ,trivial,_,(smooth.comp J.symm.contDiff).contDiffOn,EventuallyEq.rfl⟩
  let j := fun x => (⟨J x,trivial⟩ : S)
  have tj : Tendsto j (𝓝 t) (𝓝 z) := (J.continuous.subtype_mk _).continuousAt
  apply ((dv.contDiffAt (o.mem_nhds m)).comp t J.contDiff.contDiffAt).congr_of_eventuallyEq
  filter_upwards [tj.eventually ev] with x hx
  change v (J x) = c ((sphereBoundary 2).symm (g (J.symm (J x)))) at hx
  rw [J.symm_apply_apply] at hx
  exact hx.symm

theorem inCoordinates (a : High T) (b : Low T) {x : Surface 2}
    (hx : x ∈ contacts T (moved T φ a) b)
    {f} (hf : BeltSignSpec.reads T (moved T φ a) b f)
    (reg : PairedUpperGlue.regularAt x f) :
    ∃ c : Crossing.Coordinates 2, Crossing.Chart c ∧
      sphereBoundary 2 (c.symm 0) = x ∧
      (∀ᶠ u in 𝓝 (0 : V 2), ∃ z, b.val.2 z =
        T.lower.outgoing.map (moved T φ a (sphereBoundary 2 (c.symm u))) ∧
        f (sphereBoundary 2 (c.symm u)) = z.1.val) ∧
      ContDiffAt ℝ 1 (f ∘ sphereBoundary 2 ∘ c.symm) 0 ∧
      Function.Surjective (fderiv ℝ (f ∘ sphereBoundary 2 ∘ c.symm) 0) := by
  obtain ⟨c,hc,h0⟩ := JointTopology.Surgery.centered ((sphereBoundary 2).symm x)
  let σ := sphereBoundary 2 ∘ c.symm
  have center : σ 0 = x := by simp [σ,h0]
  obtain ⟨H,hH⟩ := tubeExists T.lower.handles b
  have contact := (BeltSignComparison.onBelt T b H hH _ hx).1
  have cc : ContinuousAt (moved T φ a ∘ σ) 0 :=
    (continuousMoved a).continuousAt.comp
      ((sphereBoundary 2).continuous.continuousAt.comp (c.symm.continuousAt hc.1))
  have loc : ∀ᶠ u in 𝓝 (0 : V 2), ∃ w, H.i w = moved T φ a (σ u) ∧
      f (σ u) = w.2.val := by
    have mem : (moved T φ a ∘ σ) 0 ∈ H.region := by rwa [Function.comp_apply,center]
    filter_upwards [cc.preimage_mem_nhds (H.op.mem_nhds mem)] with u hu
    obtain ⟨w,_,hw⟩ := hu
    exact ⟨w,hw,hf _ (free w) ((congrArg T.lower.outgoing.map hw.symm).trans (hH w))⟩
  obtain ⟨U,o,hz,dX⟩ := IndexGeometry.TOP08.IsolatedReattachment.normalSmooth
    (PairedUpperGlue.moved φ a.val.1) H hc (f ∘ σ) loc
  have d : ContDiffAt ℝ 1 (f ∘ σ) 0 :=
    (dX.contDiffAt (o.mem_nhds hz)).of_le (by simp)
  refine ⟨c,hc,center,?_,d,?_⟩
  · filter_upwards [loc] with u hu
    obtain ⟨w,hw,hf⟩ := hu
    exact ⟨free w,(hH w).symm.trans (congrArg T.lower.outgoing.map hw),hf⟩
  obtain ⟨g,t,gt,dg,sur⟩ := reg
  let h := c ∘ (sphereBoundary 2).symm ∘ g
  have inner : (sphereBoundary 2).symm (g t) ∈ c.source := by
    rw [gt,← h0]; exact c.map_target hc.1
  have ht : h t = 0 := by simp only [h,Function.comp_apply,gt,← h0,c.right_inv hc.1]
  have dh : DifferentiableAt ℝ h t := (chartAlong c hc g t dg inner).differentiableAt (by simp)
  have cg : Continuous g := (PairedSignSpec.round 2).isEmbedding.isInducing.continuous_iff.mpr dg.continuous
  have eq : f ∘ g =ᶠ[𝓝 t] (f ∘ σ) ∘ h := by
    filter_upwards [((sphereBoundary 2).symm.continuous.comp cg).continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds inner)] with u hu
    change f (g u) = f (sphereBoundary 2 (c.symm (c ((sphereBoundary 2).symm (g u)))))
    change (sphereBoundary 2).symm (g u) ∈ c.source at hu
    rw [c.left_inv hu,Homeomorph.apply_symm_apply]
  have dd : DifferentiableAt ℝ (f ∘ σ) (h t) := ht.symm ▸ d.differentiableAt one_ne_zero
  rw [eq.fderiv_eq,fderiv_comp t dd dh,ht] at sur
  exact fun z => by obtain ⟨v,hv⟩ := sur z; exact ⟨_,hv⟩

theorem SmoothPosition.normal (pos : SmoothPosition T φ) : NormalRegular T φ := by
  intro a b
  obtain ⟨f,read,reg⟩ := pos a b
  refine ⟨f,read,?_⟩
  have each (x : contacts T (moved T φ a) b) : ∃ α : Chart 2 x.val, BeltCount.transverse α f := by
    obtain ⟨c,hc,center,_,d,sur⟩ := inCoordinates a b x.property read (reg _ x.property)
    let e := c.symm.trans (sphereBoundary 2).toOpenPartialHomeomorph
    exact ⟨⟨e,⟨hc.1,trivial⟩,center⟩,d,sur⟩
  choose α hα using each
  exact ⟨α,hα⟩

theorem SmoothPosition.isolated (pos : SmoothPosition T φ)
    (lo : Fin n ≃ Low T) (hi : Fin n ≃ High T)
    (iso : ∀ i, Isolated T (moved T φ (hi i)) (lo i)) :
    IsolatedReattachmentSpec.Isolated T φ lo hi := by
  constructor
  · intro i j ne t h
    have mem : t ∈ contacts T (moved T φ (hi i)) (lo j) := h
    rw [(iso i).2 _ (lo.injective.ne ne)] at mem
    exact mem
  intro i
  obtain ⟨x,hx,_⟩ := (iso i).1
  have hit : x ∈ contacts T (moved T φ (hi i)) (lo i) := by rw [hx]; simp
  obtain ⟨f,read,reg⟩ := pos (hi i) (lo i)
  obtain ⟨c,hc,eq,near,_,sur⟩ := inCoordinates _ _ hit read (reg _ hit)
  refine ⟨c,hc,fun t => ?_,f ∘ sphereBoundary 2 ∘ c.symm,near,sur⟩
  change t ∈ contacts T (moved T φ (hi i)) (lo i) ↔ t = sphereBoundary 2 (c.symm 0)
  rw [eq,hx,mem_singleton_iff]

/-- Minimize the actual number of contacts among smooth transverse
positions. Equality of germs at all surviving contacts is enough to
apply minimality, even when the spheres have moved elsewhere. -/
theorem smoothMinimum [ConnectedSpace D] (hp : regularCover p)
    (inc : MatrixRealizeSpec.incidence T p (1 : MatrixRealize.Square (deckGroup p) n)) :
    ∃ φ, SmoothPosition T φ ∧ TransverseMatrix T p φ (1 : MatrixRealize.Square (deckGroup p) n) ∧
      IdentityPosition T p n φ ∧
      ∀ ψ, FixedAtContacts T φ ψ → totalContacts T φ ≤ totalContacts T ψ := by
  classical
  let P := fun m : ℕ => ∃ φ, SmoothPosition T φ ∧ totalContacts T φ = m
  have ex : ∃ m, P m := by
    obtain ⟨lo,hi,_⟩ := inc
    obtain ⟨φ,hφ⟩ := smoothStart (T := T) lo hi
    exact ⟨_,φ,hφ,rfl⟩
  obtain ⟨φ,hφ,eq⟩ := Nat.find_spec ex
  have mat := recount T (by decide) hp (R := (1 : MatrixRealize.Square (deckGroup p) n))
    inc φ hφ.normal
  refine ⟨φ,hφ,mat,positionOfCounts mat,fun ψ fix => ?_⟩
  rw [eq]
  exact Nat.find_min' ex ⟨ψ,hφ.preserve fix,rfl⟩

end Smooth
open IndexGeometry.TOP08.Geometry TwoLevelSpec JointTopology JointTopology.HandleData JointTopology.SurgeryData
open JointTopology.Homotopy JointTopology.Surgery.SDeckAction.Spec P202Specs.Topology

private def markingHomeo {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {i j : SmoothManifolds.ModelKind} {S : JointTopology.Manifold n i X}
    {T : JointTopology.Manifold m j Y} {f : X → Y}
    (h : IsDiffeomorphism S T f) : X ≃ₜ Y :=
  ⟨⟨f,h.2.choose,h.2.choose_spec.2.1,h.2.choose_spec.2.2⟩,
    continuous_iff_continuousAt.mpr (fun x => (h.1 x).1),
    continuous_iff_continuousAt.mpr (fun x => (h.2.choose_spec.1 x).1)⟩

open JointTopology.LayerData JointTopology.Incidence Set

/-- Use both ends and the body of a marked presentation to identify
the signs in the count with the signs in the smooth middle level. -/
theorem compareAt {B : IncomingManifold} (D : HCobordism B) (hd : 5 ≤ B.M.dim)
    {L N : HandleData.Closed.{0} B.M.dim} {C : Cobordism L N} (T : TwoLayer C 2)
    (a : B.M → L.X) (b : D.val.M₁ → N.X) (f : D.val.W → C.W.X)
    (sa : IsDiffeomorphism B.M.presentation L.smooth a)
    (sb : IsDiffeomorphism D.val.M₁.presentation N.smooth b)
    (sf : IsDiffeomorphism D.val.W.presentation C.W.smooth f)
    (left : f ∘ D.val.incoming.incl = C.incoming.map ∘ a)
    (right : f ∘ D.val.outgoing.incl = C.outgoing.map ∘ b)
    {M : GEO12.Manifold} (m : LevelModel T.middle M) (dm : M.dim = B.M.dim)
    {φ : ReorderData.Lower.LevelPath T.middle} (smooth : SmoothPosition T φ)
    (i : High T) (j : Low T) (A : Belt.Sphere M 2) {r : ℕ}
    (F : Belt.Sphere M r) (dr : r = B.M.dim-2)
    (u : A.domain ≃ₜ Surface 2) (v : F.domain ≃ₜ ↥(belt 2 (B.M.dim+1-2)))
    (ha : ∀ y, A.incl y = m.e (moved T φ i (u y)))
    (hb : ∀ y, T.lower.outgoing.map (m.e.symm (F.incl y)) = j.val.2 (v y).val) :
    (∀ y, PositionSpec.transverse A.domain M A.incl F.toStratum y) ∧
    ∀ x z, x ≠ z → x ∈ contacts T (moved T φ i) j → z ∈ contacts T (moved T φ i) j →
      ∀ g, BeltSignSpec.reads T (moved T φ i) j g → BeltSignSpec.opposite g x z →
        ∃ (o : GEO12.Orientation M) (s : ℝ),
          Belt.Crossing o A F (m.e (moved T φ i x)) s ∧
          Belt.Crossing o A F (m.e (moved T φ i z)) (-s) := by
  subst r
  refine BeltSignComparison.compare B D hd L N C T a b f sa sb sf left right M dm m.bd
    m.e m.plots φ i j A F u v ha hb ?_
  intro x hx
  obtain ⟨g,read,reg⟩ := smooth i j
  exact ⟨g,read,readRegular i j hx read (reg x hx)⟩

/-- At a smooth minimum, any two opposite contacts with the same
label would admit a Whitney move. Only the isolated case remains. -/
theorem matchedAtMinimum :
    ∀ {B : IncomingManifold} (D : HCobordism B), 5 ≤ B.M.dim →
      ∀ {L N : HandleData.Closed.{0} B.M.dim} {C : Cobordism L N} (T : TwoLayer C 2)
        (a : B.M → L.X) (b : D.val.M₁ → N.X) (f : D.val.W → C.W.X),
        IsDiffeomorphism B.M.presentation L.smooth a →
        IsDiffeomorphism D.val.M₁.presentation N.smooth b →
        IsDiffeomorphism D.val.W.presentation C.W.smooth f →
        f ∘ D.val.incoming.incl = C.incoming.map ∘ a →
        f ∘ D.val.outgoing.incl = C.outgoing.map ∘ b →
        ∀ {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] (p : E → C.W.X),
        regularCover p → ∀ n : ℕ, 0 < n →
        MatrixRealizeSpec.incidence T p (1 : MatrixRealize.Square (deckGroup p) n) →
        ∀ φ, SmoothPosition T φ → TransverseMatrix T p φ (1 : MatrixRealize.Square (deckGroup p) n) →
        IdentityPosition T p n φ →
        (∀ ψ, FixedAtContacts T φ ψ →
          totalContacts T φ ≤ totalContacts T ψ) →
        ∃ S : TwoLayer C 2, Nonempty (ReorderData.Matching S.lower S.upper) ∧
          MatrixRealizeSpec.incidence S p (1 : MatrixRealize.Square (deckGroup p) n) := by
  intro B D hd L N C T a b f sa sb sf left right E _ _ p reg n pos inc φ smooth mat alt least
  obtain ⟨lo,hi,hits|⟨i,j,y,l,w,e,cy,py,cl,pl,gen,opp⟩⟩ := alt
  · exact IsolatedReattachment.attach hd T p reg pos inc φ lo hi (smooth.isolated lo hi hits)
  exfalso
  let ae := markingHomeo sa
  have hc := markedHCobordism D ae (markingHomeo sb) (markingHomeo sf) left right
  let := B.connected
  let : ConnectedSpace L.X := LayerRemoval.connected ae.toHomotopyEquiv
  obtain ⟨U,du,⟨um⟩⟩ := modelExists T.initialLevel
  obtain ⟨M,dm,⟨m⟩⟩ := modelExists T.middle
  obtain ⟨conn,P,iso,inj,proj,v,hv⟩ := passage T hc hd um du m dm lo
  choose A u ha using upperSphere m φ
  obtain ⟨t,J,upper,apart⟩ := otherSpheres m φ (hi i) A u ha
  have cmp (c : High T) (b' : Fin n) := compareAt D hd T a b f sa sb sf left right m dm
    smooth c (lo b') (A c) (P.belts b') (by omega) (u c) (v b') (ha c) (hv b')
  obtain ⟨g,x,z,ne,hx,hz,mx,mz,h,read,sign⟩ := opp
  obtain ⟨o,s,cx,cz⟩ := (cmp (hi i) j).2 x z ne hx hz h read ⟨w,e,gen,sign⟩
  exact noCrossings reg (by decide) (R := (1 : MatrixRealize.Square (deckGroup p) n))
    inc mat least m (by omega) (by omega) P iso inj proj lo
    (fun j => beltImage m (lo j) _ (v j) (hv j)) (hi i) (A (hi i)) (fun t => A (J t).val)
    upper apart (fun t j => (cmp (J t).val j).1) (fun j => (cmp (hi i) j).1)
    j (u (hi i)) (v j) (ha (hi i)) (hv j) cy py cl pl ne mx mz o s cx cz

theorem cancellation : TwoLevelSpec.cancellation := by
  intro B D hd x n h
  by_cases zero : n = 0
  · subst n
    exact cancelZero hd h
  obtain ⟨L,N,C,T,a,b,f,sa,sb,sf,l,r,_,sc,reg,i,g,hi,bi,hg,inc⟩ := h
  let := sc
  simp only [Units.val_one,Matrix.map_one _ (map_zero _) (map_one _)] at inc
  obtain ⟨φ,smooth,hφ,pos,least⟩ := smoothMinimum reg inc
  obtain ⟨S,⟨m⟩,mat⟩ := matchedAtMinimum D hd T a b f sa sb sf l r _ reg n
    (Nat.pos_of_ne_zero zero) inc φ smooth hφ pos least
  obtain ⟨J,_⟩ := SingleCrossing.matched (by decide : 1 ≤ 2) (by omega : 2 < B.M.dim) S m
  refine ⟨L,N,C,S,a,b,f,sa,sb,sf,l,r,fun _ => ⟨⟨m⟩,⟨J⟩⟩,sc,reg,i,g,hi,bi,hg,?_⟩
  simpa only [Units.val_one,Matrix.map_one _ (map_zero _) (map_one _)] using mat

end IndexGeometry.TOP08.TwoLevel
