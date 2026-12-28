import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SEndLift
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.Data.List.NodupEquivFin

noncomputable section
namespace JointTopology.HAcyclic
open CategoryTheory Set HandleData SurgeryData DiskCopies LayerData DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec Homotopy.HCover.Spec
open P202Specs.Topology P202Specs.ChainLES P202Specs.RelativeSingularChains
open HomologicalComplex Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

theorem liftEnds : ends := Surgery.SEndLift.endLift

section Algebra
variable {R S M N : Type} [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] {u l : ℕ}

/-- The right inverse is the row matrix of the inverse linear equivalence.
Expand a single upper basis vector using the lower basis. -/
private lemma rowsProduct (σ : R ≃+* S) (a : Module.Basis (Fin u) R M)
    (b : Module.Basis (Fin l) R N) (f : M ≃ₗ[R] N) :
    (Matrix.of fun i j => σ (b.repr (f (a i)) j)) *
      (Matrix.of fun j i => σ (a.repr (f.symm (b j)) i)) = (1 : Matrix (Fin u) (Fin u) S) := by
  ext i k
  have h := congrFun (Surgery.SDeckHomology.rowCoordinates b a f.symm.toLinearMap (f (a i))) k
  change a.repr (f.symm (f (a i))) k =
    ∑ j, b.repr (f (a i)) j * a.repr (f.symm (b j)) k at h
  rw [f.symm_apply_apply, a.repr_self_apply] at h
  simp only [Matrix.mul_apply,Matrix.of_apply,← map_mul,← map_sum,← h,Matrix.one_apply]
  split <;> simp

private lemma rows (σ : R ≃+* S) (a : Module.Basis (Fin u) R M)
    (b : Module.Basis (Fin l) R N) (f : M ≃ₗ[R] N) : inverseRows σ u l f :=
  ⟨⟨a⟩,⟨b⟩,fun c d => ⟨_,rowsProduct σ c d f,rowsProduct σ d c f.symm⟩⟩

/-- Augment both matrices before comparing free abelian ranks. Column
multiplication here only uses the two identities over the integers. -/
private lemma sizes {G : Type} [Group G] {f : M → N}
    {σ : R ≃+* MonoidAlgebra ℤ G} (h : inverseRows σ u l f) : u = l := by
  obtain ⟨⟨a⟩,⟨b⟩,h⟩ := h
  let D := Matrix.of fun i j => σ (b.repr (f (a i)) j)
  obtain ⟨B,hD,hB⟩ := h a b
  let ε := MonoidAlgebra.lift ℤ ℤ G 1
  have dl : (D.map ε).mulVecLin.comp (B.map ε).mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul,← Matrix.map_mul,show D * B = 1 from hD,
      Matrix.map_one _ (map_zero ε) (map_one ε),Matrix.mulVecLin_one]
  have bl : (B.map ε).mulVecLin.comp (D.map ε).mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul,← Matrix.map_mul,show B * D = 1 from hB,
      Matrix.map_one _ (map_zero ε) (map_one ε),Matrix.mulVecLin_one]
  exact eq_of_fin_equiv ℤ (LinearEquiv.ofLinearMap (B.map ε).mulVecLin (D.map ε).mulVecLin bl dl)

end Algebra

private lemma inclusionIso (P : Pair.{0}) (e : ContinuousMap.HomotopyEquiv P.sub P.space)
    (he : ∀ x, e.toFun x = x.val) (n : ℤ) :
    IsIso (homologyMap (inclusion HandleBoundary.K P) n) := by
  let F := P202Specs.SingularChains.homologyFunctor ℤ ℤ n
  let f := P.inclusion
  let g : P.space ⟶ P.sub := TopCat.ofHom e.invFun
  have ef : f = TopCat.ofHom e.toFun := by ext x; exact (he x).symm
  have l : TopCat.Homotopy (f ≫ g) (𝟙 P.sub) := by
    rw [ef]
    exact e.left_inv.some
  have r : TopCat.Homotopy (g ≫ f) (𝟙 P.space) := by
    rw [ef]
    exact e.right_inv.some
  change IsIso (F.map f)
  refine ⟨F.map g,?_,?_⟩
  · rw [← F.map_comp,show F.map (f ≫ g) = F.map (𝟙 _) from
      (Singular.homology ℤ ℤ l n).1,F.map_id]
  · rw [← F.map_comp,show F.map (g ≫ f) = F.map (𝟙 _) from
      (Singular.homology ℤ ℤ r n).1,F.map_id]

/-- In the long exact sequence the projection and connecting morphism
both vanish since the inclusion induces isomorphisms. -/
private lemma relativeZero (P : Pair.{0}) (e : ContinuousMap.HomotopyEquiv P.sub P.space)
    (he : ∀ x, e.toFun x = x.val) (n : ℤ) : Subsingleton (H P n) := by
  let S := sequence HandleBoundary.K P
  obtain ⟨h,_⟩ := Singular.ordinary_les.{0,0,0} ℤ ℤ
  have se := shortExact_of_degreewise_shortExact S (h P)
  have iso (i : ℤ) : IsIso (homologyMap S.f i) := inclusionIso P e he i
  have r : (ComplexShape.down ℤ).Rel n (n-1) := by simp
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply (se.homology_exact₃ n (n-1) r).isZero_of_both_zeros
  · change homologyMap S.g n = 0
    rw [← cancel_epi (homologyMap S.f n),← homologyMap_comp,S.zero,homologyMap_zero,
      Limits.comp_zero]
  · change se.δ n (n-1) r = 0
    rw [← cancel_mono (homologyMap S.f (n-1)),se.δ_comp,Limits.zero_comp]

/-- Remove the redundant outer subtype over the full range. -/
private lemma liftedZero {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    {p : E → B} {A : Set B} (h : Surgery.SEndLift.Spec.Lifted p A) :
    ∀ n, Subsingleton (H (liftedPair p (range id) A) n) := by
  obtain ⟨_,_,e,he⟩ := h
  let P := liftedPair p (range id) A
  let a : P.sub ≃ₜ (p ⁻¹' A) :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,⟨_,rfl⟩⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let b : E ≃ₜ P.space :=
    { toFun := fun x => ⟨x,⟨_,rfl⟩⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact relativeZero P ((a.toHomotopyEquiv.trans e).trans b.toHomotopyEquiv)
    (fun x => Subtype.ext (congrFun he (a x)))

/-- Disjoint blocks have no repetitions. Reindex the core basis by
the positions in the original list, including the empty list. -/
private lemma layerBasis {B E : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace E]
    [ConnectedSpace E] {p : E → B} (hp : regularCover p)
    {d k q : ℕ} {L M : Closed.{0} d} {W Y : Body (d+1)}
    {F : Face W L} {G : Face Y M} (P : HandleLayer F G k q)
    (hc : CompactSpace W.X) {j : Y.X → B} (hj : IsEmbedding j) :
    let A := j '' range P.old
    let V := range j
    let Q := H (liftedPair p V A) k
    let R := MonoidAlgebra ℤ (deckGroup p)
    ∃ m : Module R Q, letI := m
      (∀ (r : R) (x : Q), r • x = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom r x) ∧
      Nonempty (Module.Basis (Fin P.marks.length) R Q) := by
  classical
  have nd : (blocks P).Nodup := by
    apply (LayerRetract.layerMotion P (.inl hc)).1.2.2.imp
    intro a b hab he
    subst b
    let x := axis k q ⟨0,by simp⟩
    exact disjoint_left.mp hab (mem_range_self x) (mem_range_self x)
  obtain ⟨_,⟨l,hl⟩,bases⟩ := OneLayer.diskCell hp P (.inl hc) hj
  obtain ⟨o,⟨_,ho⟩,_⟩ := DLinearSign.generators ℤ k (DiskSpec.E k)
    (ContinuousLinearEquiv.refl ℝ _) 1
  obtain ⟨_,_,_,_,m,hm,b,_⟩ := (bases l hl).2 (fun _ => o) (fun _ => ho)
  refine ⟨m,hm,⟨b.reindex ?_⟩⟩
  exact (List.Nodup.getEquiv _ nd).symm.trans (finCongr (by simp [blocks]))

/-- Forgetting the outer subtype commutes with every deck action. -/
private lemma flatLinear {B E : Type} [TopologicalSpace E] (p : E → B)
    (A D : Set B) (j : ℤ) :
    actsLinearly (lowerAction p (MonoidHom.id _) (range id) A D)
      (action p (MonoidHom.id _) D A) j j (pushH j (Incidence.forgetOuter p A D)) := by
  apply Surgery.SDeckHomology.linear_of_commutes
  intro g
  let F := relativeHomologyFunctor ℤ ℤ j
  let f := Incidence.forgetOuter p A D
  change F.map f ≫ F.map (pairAction p D A g).asHom =
    F.map (lowerPairAction p (MonoidHom.id _) (range id) A D g).asHom ≫ F.map f
  rw [← F.map_comp,← F.map_comp]
  rfl

/-- The initial stage is the entire embedded cylinder. Its zero section
is the incoming face by the two base compatibility equations. -/
private lemma collarZero {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M}
    (T : TwoLayer C k) {E : Type} [TopologicalSpace E] {p : E → C.W.X}
    (h : Surgery.SEndLift.Spec.EndResult p C.incoming.map) :
    ∀ n, Subsingleton (H (liftedPair p (range id) (T.upper.old '' range T.lower.old)) n) := by
  have hu := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
  have hl := (LayerRetract.layerMotion T.lower (.inl T.initial.compact)).1.1.isEmbedding
  let j := T.upper.old ∘ T.lower.old ∘ T.cylinder.j
  have hj : IsEmbedding j := hu.comp (hl.comp T.cylinder.product.1.1.isEmbedding)
  have hz (x : L.X) : j (x,0) = C.incoming.map x := by
    unfold j
    simp only [Function.comp_apply,T.cylinder.base]
    exact (congrArg T.upper.old (congrFun T.lowerBase x)).trans (congrFun T.upperBase x)
  have eq : T.upper.old '' range T.lower.old = range j := by
    unfold j
    rw [Set.range_comp,Set.range_comp,T.cylinder.product.2.range_eq,Set.image_univ]
  rw [eq]
  exact liftedZero (h.2.2 _ (convex_Icc _ _) 0 j hj hz)

theorem invertible : matrix := by
  intro d k L M C T hC hc b
  obtain ⟨⟨hl,hs⟩,hpath,hend⟩ := liftEnds C hC hc
  let p : Total b → C.W.X := SubgroupCover.endpoint ⊥
  obtain ⟨hp,e,he⟩ := Surgery.SDeckAction.universalDeck hs b
  have sc : SimplyConnectedSpace (Total b) :=
    (Homotopy.HCover.universalCover.{0,0} C.W.X hs b).2.1
  let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  let V := range (id : C.W.X → C.W.X)
  let D := range T.upper.old
  let A := T.upper.old '' range T.lower.old
  let S := liftedSequence p V (show A ⊆ D from image_subset_range _ _)
  let i : ℤ := ↑(k+1 : ℕ)
  let j : ℤ := k
  let U := H (liftedPair p V D) i
  let F := H (liftedPair p D A) j
  let R := MonoidAlgebra ℤ (deckGroup p)
  have zero : ∀ n, Subsingleton (S.X₂.homology n) :=
    collarZero T (hend p hp.1 sc).1
  have emb := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
  obtain ⟨n,hn,⟨a⟩⟩ := layerBasis hp T.lower T.initial.compact emb
  have up := layerBasis hp T.upper T.intermediate.compact (j := id) IsEmbedding.id
  dsimp only at up
  rw [Set.image_id] at up
  obtain ⟨m,hm,⟨c⟩⟩ := up
  let : Module R U := m
  let : Module R F := n
  obtain ⟨h,_,_,hd,_⟩ := Incidence.intersectionMatrix.1 T hp
  have rel : (ComplexShape.down ℤ).Rel i j := by simp [i,j]
  let t := connecting h i j rel
  let q := pushH j (Incidence.forgetOuter p A D)
  let δ : U ⟶ F := t ≫ q
  have iso : IsIso t :=
    (shortExact_of_degreewise_shortExact S h).isIso_δ i j rel
      (ModuleCat.isZero_iff_subsingleton.mpr (zero i))
      (ModuleCat.isZero_iff_subsingleton.mpr (zero j))
  have iq : IsIso q :=
    ((relativeHomologyFunctor ℤ ℤ j).mapIso (HandleBoundary.flatten p A D)).isIso_hom
  have idel : IsIso δ := by unfold δ; infer_instance
  let f : U →ₗ[R] F :=
    { toFun := δ
      map_add' := map_add δ.hom
      map_smul' := by
        intro r x
        change δ (r • x) = r • δ x
        rw [hm,hn]
        exact (congrArg q (hd r x)).trans (flatLinear p A D j r (t x)) }
  let g := LinearEquiv.ofBijective f (asIso δ).toLinearEquiv.bijective
  have inv := rows (MonoidAlgebra.mapDomainRingEquiv ℤ e.symm) c a g
  exact ⟨zero,sizes inv,e,h,m,n,he,hm,hn,g,fun _ => rfl,inv⟩

end JointTopology.HAcyclic
