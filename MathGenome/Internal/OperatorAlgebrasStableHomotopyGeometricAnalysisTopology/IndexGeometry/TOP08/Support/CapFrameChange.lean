import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CapFrameChange

noncomputable section
namespace IndexGeometry.TOP08.CapFrameChange
open SimpleMaps SmoothPDSpec DeckSpec KernelDuality.Faces CapSection.Reversed CapSectionSpec
open P202.Cellular P202Specs.Topology JointTopology.Homotopy
open CategoryTheory JointTopology.CellComparison SimpleMaps.Transport
open KTheoryFoundations.EquivariantPrismChainsSpec LocalSpec HomologicalComplex
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    {f g : C(X,Y)} {b : Y} {A : Subcomplex X} {ω : ∀ k, DiskOrientation.{0} k}
    {l : Choices f b A} {r : Choices g b A}
    [cf : CWStructure (DeckSpec.Space f b)] [cg : CWStructure (DeckSpec.Space g b)]
    {P : Frame f b A ω l} {Q : Frame g b A ω r}
    {M N : Chains (Pi1 Y b)}

omit [CWStructure Y] [ConnectedSpace Y] in
theorem finiteBase (m : Enumeration P M) (he : A.carrier = ∅) :
    Finite (Σ n, Cell X n) := by
  obtain ⟨_,h,bound⟩ := M.bounded
  let e (n : ℕ) := (m.index n).trans (DeckChains.Assembly.absCell he n)
  apply Finite.of_surjective (fun z : Σ n : Fin (h.toNat+1), Fin (M.r n.val) =>
    (⟨z.1.val,e z.1.val z.2⟩ : Σ i, Cell X i))
  rintro ⟨n,x⟩
  obtain ⟨j,rfl⟩ := (e n).surjective x
  have hn : n < h.toNat + 1 := by
    by_contra hn
    have hz := bound n (Or.inr (by omega))
    have := j.isLt
    omega
  exact ⟨⟨⟨n,hn⟩,j⟩,rfl⟩

/-- Compare two cellular readings along a lift over the identity of the base.
Keeping the two maps distinct here allows unrelated cover structures at specialization. -/
theorem compareFrames (m : Enumeration P M) (d : Enumeration Q N)
    (T : Transport.Over f g b b (MonoidHom.id _)) :
    ∃ (p : Map M N) (W : KernelDuality.Faces.Track (DeckSpec.Space f b) N),
      Monomial p ∧
      Between (relabel p (KernelDuality.Faces.read (X := X) (Y := Y) m))
        (fun i x => KernelDuality.Faces.read (X := X) (Y := Y) d i
          (CapSection.Reversed.post (TopCat.ofHom T.map) x)) W ∧
      (∀ i j, Good (X := X) (Y := Y) A.carrier
        (KernelDuality.Faces.component (W i) j)) ∧
      (∀ i j, Good (X := X) (Y := Y) A.carrier
        (KernelDuality.Faces.component (relabel p (KernelDuality.Faces.read (X := X) (Y := Y) m) i) j)) := by
  have cov := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨p,hp,mono⟩ := overMonomial m d T cov
  let F := Over.cell P Q T
  let hF := Over.stable P Q T
  have equiv (k : Pi1 Y b) x :
      F.map ((P.action.act k).map x) = (Q.action.act k).map (F.map x) := by
    rw [P.acts,Q.acts]
    exact T.equiv k x
  obtain ⟨R,H,hr,eH⟩ := DeckChains.cellular_factor P.action Q.action (MonoidHom.id _)
    F hF P.cmp Q.cmp equiv
  obtain ⟨_,L,eL⟩ := CapSection.transportPush P.cmp Q.cmp F.map hF equiv
  let J := Homotopy.ofEq (Category.assoc P.cmp.e.hom (continuousPush P.B Q.B F.map hF) Q.cmp.e.inv).symm
  let K := L.trans ((J.trans H).compLeft P.cmp.e.inv)
  have eK (k : Pi1 Y b) i j :
      (leftS P.action k).f i ≫ K.hom i j = K.hom i j ≫ leftC Q.action k j := by
    simp only [K,J,Homotopy.trans_hom,Homotopy.compLeft_hom,Homotopy.ofEq_hom,Pi.zero_apply,
      zero_add,Preadditive.comp_add,Preadditive.add_comp,eL]
    congr 1
    erw [← Category.assoc,P.cmp.backward,Category.assoc,eH]
    rfl
  have eq (i : ℕ) x : p.app i (coord m i x) = coord d i (R.f i x) := by
    rw [hr]; exact hp i x
  let S := continuousPush P.B Q.B F.map hF
  have eg (i : ℕ) (x : DualCells.S (DeckSpec.Space f b) i) :
      S.f i (gen P x) = gen Q (CapSection.Reversed.post (TopCat.ofHom T.map) x) := by
    have h := congrArg (fun j => j.f i (Finsupp.single x (1 : ℤ)))
      (P202Specs.RelativeSingularChains.projection_map
        (P202Specs.SingularChains.chainFunctor ℤ ℤ) (continuousPair P.B Q.B F.map hF))
    change S.f i (gen P x) = Singular.π (TSpace g b) Q.B.carrier i
      (Finsupp.mapDomain (CapSection.Reversed.post (n := i) (TopCat.ofHom F.map))
        (Finsupp.single x 1)) at h
    rw [Finsupp.mapDomain_single] at h
    exact h
  let W := fun i : ℕ => test P Q d (K.symm.hom i (i+1))
  let u := fun i : ℕ => fun x => KernelDuality.Faces.read (X := X) (Y := Y) d i
    (CapSection.Reversed.post (TopCat.ofHom T.map) x)
  have eu (i : ℕ) x : u i x = coord d i (Q.cmp.e.inv.f i (S.f i (gen P x))) := by
    rw [eg]
    rfl
  refine ⟨p,W,mono,⟨?_,?_⟩,?_,?_⟩
  · intro j
    funext x
    suffices p.app (0 : ℕ) (coord m 0 (P.cmp.e.inv.f 0 (gen P x))) =
        u 0 x + N.d (0 : ℕ) (W 0 x) from congrFun this j
    unfold W test
    rw [eq,eu,coord_boundary,← map_add]
    apply congrArg
    have ht := K.symm.comm 0
    rw [dNext_eq_zero _ _ (by simp),zero_add,
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),comp_f,comp_f] at ht
    exact (congrArg (fun j => j (gen P x)) ht).trans (add_comm _ _)
  · intro i j
    funext x
    have h : p.app (i+1 : ℕ) (coord m (i+1) (P.cmp.e.inv.f (i+1) (gen P x))) =
        u (i+1) x + N.d (i+1 : ℕ) (W (i+1) x) + testDiff (W i) x := by
      unfold W
      rw [test_diff]
      unfold test
      rw [eq,eu,coord_boundary,← map_add,← map_add]
      apply congrArg
      have ht := K.symm.comm (i+1)
      rw [dNext_nat,prevD_eq _ (show (ComplexShape.down ℕ).Rel (i+1+1) (i+1) from rfl),
        comp_f,comp_f] at ht
      refine (congrArg (fun j => j (gen P x)) ht).trans ?_
      change K.symm.hom i (i+1) ((Sing P.B).d (i+1) i (gen P x)) +
        (CCell Q.B).d (i+1+1) (i+1) (K.symm.hom (i+1) (i+1+1) (gen P x)) +
        Q.cmp.e.inv.f (i+1) (S.f (i+1) (gen P x)) = _
      rw [add_comm (K.symm.hom _ _ _ + _),add_comm (K.symm.hom _ _ _),← add_assoc]
    have h' := congrFun h j
    simp only [Pi.add_apply,testDiff,Finset.sum_apply,Pi.smul_apply] at h'
    exact h'
  · intro i j
    refine ⟨fun x hx => congrFun (test_zero P Q d _ x hx) j,?_⟩
    intro x y k h
    apply congrFun (test_equiv P Q d (K.symm.hom i (i+1)) _ x y k h)
    intro z
    simp only [Homotopy.symm_hom,Preadditive.comp_neg,Preadditive.neg_comp,eK]
  · intro i j
    constructor
    · intro x hx
      change p.app i (mainTest P m i x) j = _
      rw [mainTest,test_zero P P m _ x hx,map_zero]
      rfl
    intro x y k h
    change p.app i (mainTest P m i y) j = unitG b k * p.app i (mainTest P m i x) j
    rw [mainTest,test_equiv P P m _ (fun z => P.cmp.backward z i) x y k h,map_smul]
    rfl

/-- Absolute-to-relative simplicity in independent cellular coordinates. -/
theorem independent : CapFrameChangeSpec.Independent := by
  intro X Y cx cy conn A n f b R empty ω x w hw common a a' c d P Q M C V m m' E
  have cov := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1
  have : Finite (Σ i, Cell X i) := finiteBase (cf := c) (X := X) (Y := Y) m empty
  obtain ⟨t,frames⟩ := DeckChains.frames f b cov
  obtain ⟨U⟩ := frames R ω a
  obtain ⟨U'⟩ := frames A ω a'
  obtain ⟨L,⟨l⟩⟩ := GeometryRows.enumerate U
  obtain ⟨L',⟨l'⟩⟩ := GeometryRows.enumerate U'
  obtain ⟨B,⟨F⟩⟩ := SmoothPD.Adjoint.dualExists n L
  have hs : Simple F (entries w (KernelDuality.Faces.read (X := X) (Y := Y) l)
      (KernelDuality.Faces.read (X := X) (Y := Y) l')) :=
    @common a a' t U U' L L' B l l' F
  let T : Transport.Over f f b b (MonoidHom.id _) :=
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨p,H,hp,hH,gH,gp⟩ := @compareFrames X Y cx cy conn f f b R ω a a t c U P L M l m T
  obtain ⟨q,K,hq,hK,gK,gq⟩ := @compareFrames X Y cx cy conn f f b A ω a' a' t d U' Q L' C l' m' T
  have postId (i : ℕ) (s : DualCells.S (DeckSpec.Space f b) i) :
      CapSection.Reversed.post (TopCat.ofHom T.map) s = s := by
    change (TopCat.toSSet.map (𝟙 (TopCat.of (DeckSpec.Space f b)))).app _ s = _
    rw [TopCat.toSSet.map_id]
    rfl
  simp only [postId] at hH hK
  have h₁ := hs.relabel E p q hp hq
  have hc : SmoothPDSpec.push (down (X := X) (Y := Y) f b) n w ∈ PDSpec.cycles A.carrier n :=
    by
      rw [show SmoothPDSpec.push (down (X := X) (Y := Y) f b) n w = x.val from hw]
      exact x.property
  have sub : A.carrier ⊆ R.carrier ∨ A.carrier ⊆ A.carrier := Or.inr (Set.Subset.refl _)
  have h₂ := h₁.change _ (front_change w hH
    (through_comm q (read_comm (X := X) (Y := Y) l'))
    (fun i j e k s => stokes (gH i k) (gq j s) sub w e hc))
  have result := h₂.change _ (back_change w hK
    (@read_comm X Y cx b R ω f a c P M m)
    (fun i j e k s => stokes (@read_good X Y cx b R ω f a c P M m i k) (gK j s) sub w e hc))

  exact result
end IndexGeometry.TOP08.CapFrameChange
