import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SStabilize
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleOperations

namespace JointTopology.SStabilize
noncomputable section
open SmoothManifolds ModelData AtlasData BundleOperationsData StableNormalDefs
open FrameData BundleOperations QuotientBundles Filter Topology
universe u v w z t l h

variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M}
  {p : ℕ} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean p) E)]
  (B : SmoothVectorBundle S p ι E)
  {q : ℕ} {κ : Type z} {F : M → Type t}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean q) F)]
  (C : SmoothVectorBundle S q κ F)
  {d : ℕ} {τ : Type l} {G : M → Type h}
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)]
  [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean d) G)]
  (D : SmoothVectorBundle S d τ G)

def Regular (x : M) (f : ∀ y, E y) :=
  ∀ i, x ∈ B.baseSet i → VectorSmoothAt S.smoothStructure.val
    (fun y => (B.trivialization i ⟨y, f y⟩).2) x

theorem regularFrame (x : M) (i : ι) (hi : x ∈ B.baseSet i) (v : ModelData.Euclidean p) :
    Regular B x (fun y => (B.trivialization i).symm y v) := by
  intro j hj
  apply ((bundleTransitionOperator_smooth B i j x hi hj).clm_apply
    (VectorSmoothAt.const _ v x)).congr
  filter_upwards [((bundlePresentation B).isOpen_domain i).mem_nhds hi,
    ((bundlePresentation B).isOpen_domain j).mem_nhds hj] with y hy hz
  exact bundleTransitionOperator_apply B i j y hy hz v

theorem regularMap (L : ∀ x, E x →ₗ[ℝ] F x) (hL : BundleDefs.IsMorphism B C L)
    (x : M) (f : ∀ y, E y) (hf : Regular B x f) :
    Regular C x (fun y => L y (f y)) := by
  intro j hj
  obtain ⟨i, hi⟩ := B.covers x
  let v (y : M) (k : Fin p) := (C.trivialization j
    ⟨y, L y ((B.trivialization i).symm y (Pi.single k 1))⟩).2
  have hv := columnOperator_smooth (A := S.smoothStructure.val) (v := v) (p := x)
    (fun k => hL i j k x ⟨hi,hj⟩)
  apply (hv.clm_apply (hf i hi)).congr
  filter_upwards [((bundlePresentation B).isOpen_domain i).mem_nhds hi,
    ((bundlePresentation C).isOpen_domain j).mem_nhds hj] with y hy hz
  let e := B.fiberCoordinates i y hy
  let g := C.fiberCoordinates j y hz
  have he : (columnOperator (v y)).toLinearMap =
      g.toLinearMap.comp ((L y).comp e.symm.toLinearMap) := by
    apply (Pi.basisFun ℝ (Fin p)).ext
    intro k
    rw [Pi.basisFun_apply]
    exact columnOperator_single (v y) k
  change (columnOperator (v y)).toLinearMap (e (f y)) = g (L y (f y))
  rw [he]
  simp

theorem regularIso (I : BundleDefs.Isomorphism B C) (x : M) (f : ∀ y, E y) :
    Regular C x (fun y => I.val y (f y)) ↔ Regular B x f := by
  refine ⟨fun h => ?_, regularMap B C _ I.property.1 x f⟩
  have hh := regularMap C B _ I.property.2 x _ h
  simpa using hh

theorem isoOfRegular (e : ∀ x, E x ≃ₗ[ℝ] F x)
    (he : ∀ x (f : ∀ y, E y), Regular C x (fun y => e y (f y)) ↔ Regular B x f) :
    Nonempty (BundleDefs.Isomorphism B C) := by
  refine ⟨e, ?_, ?_⟩
  · intro i j k x hx
    exact ((he x _).2 (regularFrame B x i hx.1 (Pi.single k 1))) j hx.2
  · intro j i k x hx
    have h := (he x (fun y => (e y).symm ((C.trivialization j).symm y (Pi.single k 1)))).1
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h (regularFrame C x j hx.1 _) i hx.2

theorem trivialExists (S : Manifold m a M) (r : ℕ) : Nonempty (TrivialBundle S r) := by
  let P : CoordinatePresentation S r Unit (fun _ => ModelData.Euclidean r) :=
    { domain := fun _ => Set.univ
      isOpen_domain := fun _ => isOpen_univ
      covers := fun _ => ⟨(), Set.mem_univ _⟩
      coord := fun _ _ _ => LinearEquiv.refl ℝ _
      transition := fun _ _ _ => ContinuousLinearMap.id ℝ _
      transition_eq := by intros; rfl
      smooth := fun _ _ x _ _ => VectorSmoothAt.const _ _ x }
  obtain ⟨V, h, g⟩ := P.exists_bundle
  exact ⟨V, h (), fun x v => g () x (Set.mem_univ _) v⟩

theorem regularTrivial {r : ℕ} (R : TrivialBundle S r) (x : M)
    (f : M → ModelData.Euclidean r) :
    letI := R.val.topology
    Regular R.val.bundle x f ↔ VectorSmoothAt S.smoothStructure.val f x := by
  let := R.val.topology
  obtain ⟨hb, hc⟩ := R.property
  constructor
  · intro h
    exact (h () (hb.symm ▸ Set.mem_univ x)).congr (Eventually.of_forall fun y => hc y (f y))
  · intro h i _
    cases i
    exact h.congr (Eventually.of_forall fun y => (hc y (f y)).symm)

theorem regularSum (V : DirectSumBundle B C) (x : M) (f : ∀ y, E y × F y) :
    letI := V.space.topology
    Regular V.space.bundle x f ↔
      Regular B x (fun y => (f y).1) ∧ Regular C x (fun y => (f y).2) := by
  let := V.space.topology
  let e := (sumCoordinates p q).toContinuousLinearEquiv
  let b (i : ι) (y : M) := (B.trivialization i ⟨y, (f y).1⟩).2
  let c (j : κ) (y : M) := (C.trivialization j ⟨y, (f y).2⟩).2
  let g (i : ι) (j : κ) (y : M) := (V.space.bundle.trivialization (i,j) ⟨y, f y⟩).2
  have eq (i : ι) (j : κ) (hx : x ∈ V.space.bundle.baseSet (i,j)) :
      (fun y => e (b i y, c j y)) =ᶠ[𝓝 x] g i j := by
    filter_upwards [((bundlePresentation V.space.bundle).isOpen_domain (i,j)).mem_nhds hx] with y hy
    funext k
    change sumCoordinates p q (b i y, c j y) k = _
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · rw [sumCoordinates_left]
      exact (V.coordinates_left (i,j) y hy (f y) l).symm
    · rw [sumCoordinates_right]
      exact (V.coordinates_right (i,j) y hy (f y) l).symm
  constructor
  · intro h
    have pair (i : ι) (j : κ) (hi : x ∈ B.baseSet i) (hj : x ∈ C.baseSet j) :
        VectorSmoothAt S.smoothStructure.val (fun y => (b i y, c j y)) x := by
      have hx : x ∈ V.space.bundle.baseSet (i,j) := (V.baseSet _).symm ▸ ⟨hi,hj⟩
      apply ((h (i,j) hx).postcomp e.symm.contDiff).congr
      filter_upwards [eq i j hx] with y hy
      exact (congrArg e.symm hy.symm).trans (e.symm_apply_apply _)
    obtain ⟨i,hi⟩ := B.covers x
    obtain ⟨j,hj⟩ := C.covers x
    exact ⟨fun k hk => (pair k j hk hj).postcomp contDiff_fst,
      fun k hk => (pair i k hi hk).postcomp contDiff_snd⟩
  · rintro ⟨h,k⟩ ⟨i,j⟩ hx
    have hm := hx
    rw [V.baseSet] at hm
    exact (((h i hm.1).prod (k j hm.2)).postcomp e.contDiff).congr (eq i j hx)

theorem stableRefl : StablyEquivalent B B := by
  obtain ⟨R⟩ := trivialExists S 0
  let := R.val.topology
  obtain ⟨V⟩ := exists_directSum B R.val.bundle
  let := V.space.topology
  exact ⟨0, 0, R, R, V, V, isoOfRegular V.space.bundle V.space.bundle
    (fun _ => LinearEquiv.refl ℝ _) (fun _ _ => Iff.rfl)⟩

theorem stableSymm : StablyEquivalent B C → StablyEquivalent C B := by
  rintro ⟨r,s,R,U,L,K,⟨I⟩⟩
  exact ⟨s,r,U,R,K,L,⟨fun x => (I.val x).symm,I.property.2,I.property.1⟩⟩
theorem compareSplittings {r s : ℕ} (R : TrivialBundle S r) (U : TrivialBundle S s)
    (L : DirectSumBundle D B) (K : DirectSumBundle D C) :
  letI := R.val.topology
  letI := U.val.topology
  letI := L.space.topology
  letI := K.space.topology
  Nonempty (BundleDefs.Isomorphism L.space.bundle R.val.bundle) →
  Nonempty (BundleDefs.Isomorphism K.space.bundle U.val.bundle) →
  ∃ (X : DirectSumBundle B U.val.bundle) (Y : DirectSumBundle R.val.bundle C),
    letI := X.space.topology
    letI := Y.space.topology
    Nonempty (BundleDefs.Isomorphism X.space.bundle Y.space.bundle) := by
  let := R.val.topology
  let := U.val.topology
  let := L.space.topology
  let := K.space.topology
  rintro ⟨I⟩ ⟨J⟩
  obtain ⟨X⟩ := exists_directSum B U.val.bundle
  obtain ⟨Y⟩ := exists_directSum R.val.bundle C
  let := X.space.topology
  let := Y.space.topology
  refine ⟨X,Y,isoOfRegular X.space.bundle Y.space.bundle (fun x =>
    ((LinearEquiv.refl ℝ (E x)).prodCongr (J.val x).symm).trans
      ((LinearEquiv.prodAssoc ℝ (E x) (G x) (F x)).symm.trans
        (((LinearEquiv.prodComm ℝ (E x) (G x)).trans (I.val x)).prodCongr
          (LinearEquiv.refl ℝ (F x))))) ?_⟩
  intro x f
  let g := fun y => (J.val y).symm (f y).2
  have hj := regularIso K.space.bundle U.val.bundle J x g
  simp only [g, LinearEquiv.apply_symm_apply] at hj
  rw [regularSum D C K] at hj
  rw [regularSum B U.val.bundle X, regularSum R.val.bundle C Y]
  change (Regular R.val.bundle x (fun y => I.val y ((g y).1,(f y).1)) ∧
    Regular C x (fun y => (g y).2)) ↔ _
  rw [regularIso L.space.bundle R.val.bundle I x (fun y => ((g y).1,(f y).1)),
    regularSum D B L, hj]
  exact (and_congr (and_comm) Iff.rfl).trans and_assoc

theorem regularJoin {r s : ℕ} (R : TrivialBundle S r) (U : TrivialBundle S s)
    (T : TrivialBundle S (r+s)) (x : M) (f : M → ModelData.Euclidean r)
    (g : M → ModelData.Euclidean s) :
    letI := R.val.topology
    letI := U.val.topology
    letI := T.val.topology
    Regular T.val.bundle x (fun y => sumCoordinates r s (f y,g y)) ↔
      Regular R.val.bundle x f ∧ Regular U.val.bundle x g := by
  rw [regularTrivial T, regularTrivial R, regularTrivial U]
  let e := (sumCoordinates r s).toContinuousLinearEquiv
  constructor
  · intro h
    have hh : VectorSmoothAt S.smoothStructure.val (fun y => (f y,g y)) x :=
      (h.postcomp e.symm.contDiff).congr (Eventually.of_forall fun y => e.symm_apply_apply _)
    exact ⟨hh.postcomp contDiff_fst, hh.postcomp contDiff_snd⟩
  · exact fun h => (h.1.prod h.2).postcomp e.contDiff

/-- Add a further trivial summand to each isomorphism and exchange the
two trivial factors on the common middle bundle. -/
theorem stableTrans : StablyEquivalent B C → StablyEquivalent C D → StablyEquivalent B D := by
  rintro ⟨r,s,R,U,L,K,⟨I⟩⟩ ⟨i,j,P,Q,A,H,⟨J⟩⟩
  obtain ⟨T⟩ := trivialExists S (r+i)
  obtain ⟨W⟩ := trivialExists S (j+s)
  let := T.val.topology
  let := W.val.topology
  let := R.val.topology
  let := U.val.topology
  let := P.val.topology
  let := Q.val.topology
  let := L.space.topology
  let := K.space.topology
  let := A.space.topology
  let := H.space.topology
  obtain ⟨X⟩ := exists_directSum B T.val.bundle
  obtain ⟨Y⟩ := exists_directSum D W.val.bundle
  let := X.space.topology
  let := Y.space.topology
  let e (x : M) : (E x × ModelData.Euclidean (r+i)) ≃ₗ[ℝ] G x × ModelData.Euclidean (j+s) :=
    ((LinearEquiv.refl ℝ (E x)).prodCongr (sumCoordinates r i).symm) ≪≫ₗ
    (LinearEquiv.prodAssoc ℝ _ _ _).symm ≪≫ₗ
    ((I.val x).prodCongr (LinearEquiv.refl ℝ (ModelData.Euclidean i))) ≪≫ₗ
    (LinearEquiv.prodAssoc ℝ _ _ _) ≪≫ₗ
    ((LinearEquiv.refl ℝ (F x)).prodCongr (LinearEquiv.prodComm ℝ _ _)) ≪≫ₗ
    (LinearEquiv.prodAssoc ℝ _ _ _).symm ≪≫ₗ
    ((J.val x).prodCongr (LinearEquiv.refl ℝ (ModelData.Euclidean s))) ≪≫ₗ
    (LinearEquiv.prodAssoc ℝ _ _ _) ≪≫ₗ
    ((LinearEquiv.refl ℝ (G x)).prodCongr (sumCoordinates j s))
  refine ⟨r+i,j+s,T,W,X,Y,isoOfRegular X.space.bundle Y.space.bundle e ?_⟩
  intro x f
  let z := fun y => (sumCoordinates r i).symm (f y).2
  let b := fun y => ((f y).1,(z y).1)
  let c := fun y => I.val y (b y)
  let a := fun y => ((c y).1,(z y).2)
  let d := fun y => J.val y (a y)
  have hi := regularIso L.space.bundle K.space.bundle I x b
  rw [regularSum B R.val.bundle L, regularSum C U.val.bundle K] at hi
  have hj := regularIso A.space.bundle H.space.bundle J x a
  rw [regularSum C P.val.bundle A, regularSum D Q.val.bundle H] at hj
  have hz := regularJoin R P T x (fun y => (z y).1) (fun y => (z y).2)
  simp only [Prod.mk.eta, z, LinearEquiv.apply_symm_apply] at hz
  rw [regularSum B T.val.bundle X, regularSum D W.val.bundle Y]
  change (Regular D x (fun y => (d y).1) ∧
    Regular W.val.bundle x (fun y => sumCoordinates j s ((d y).2,(c y).2))) ↔ _
  rw [regularJoin Q U W x (fun y => (d y).2) (fun y => (c y).2), hz]
  change (Regular C x (fun y => (c y).1) ∧ Regular U.val.bundle x (fun y => (c y).2) ↔
    Regular B x (fun y => (f y).1) ∧ Regular R.val.bundle x (fun y => (z y).1)) at hi
  change (Regular D x (fun y => (d y).1) ∧ Regular Q.val.bundle x (fun y => (d y).2) ↔
    Regular C x (fun y => (c y).1) ∧ Regular P.val.bundle x (fun y => (z y).2)) at hj
  rw [← and_assoc, hj, and_right_comm, hi, and_assoc]

end
end JointTopology.SStabilize
