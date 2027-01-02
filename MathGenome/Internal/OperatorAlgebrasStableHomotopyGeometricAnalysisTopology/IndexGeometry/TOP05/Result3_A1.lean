import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A1
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Additivity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWQuotient
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CentralLocalization

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs JointGeometry.CWReplacement.LoopTelescopeModel
open JointGeometry.StableModels JointTopology.Homotopy P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP05.PeriodicK
open PeriodicSpec CentralSpec.Periodic ConnectiveSpec OrthogonalSpec TriangleSpec
open ConnectedLiftSpec (post)
open BundleKSpec (reduced suspended pairSpace)
open CofiberSpec (cls)
set_option maxHeartbeats 1000000

section
variable {X Y Z : BasedSpace.{0}}
def join (g k : BasedMap X (loops Y)) : BasedMap X (loops Y) where
  hom := ⟨fun x => (asPath (g x)).trans (asPath (k x)),
    Path.continuous_trans.comp (g.hom.continuous.prodMk k.hom.continuous)⟩
  point_eq := by
    apply loop_ext
    intro t
    change ((asPath (g X.point)).trans (asPath (k X.point))) t = _
    rw [g.point_eq,k.point_eq,Path.trans_apply]
    split <;> rfl

lemma join_congr {a b c d : BasedMap X (loops Y)} (h : cls a = cls c) (i : cls b = cls d) :
    cls (join a b) = cls (join c d) := by
  obtain ⟨H⟩ := (show a.hom.HomotopicRel c.hom {X.point} from Quotient.exact h)
  obtain ⟨G⟩ := (show b.hom.HomotopicRel d.hom {X.point} from Quotient.exact i)
  apply Quotient.sound
  refine ⟨{ toContinuousMap := ⟨fun p => (asPath (H p)).trans (asPath (G p)),
              Path.continuous_trans.comp (H.continuous.prodMk G.continuous)⟩
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_
            prop' := fun t x hx => ?_ }⟩
  · exact congrArg₂ (fun x y : loops Y => (asPath x).trans (asPath y)) (H.apply_zero x) (G.apply_zero x)
  · exact congrArg₂ (fun x y : loops Y => (asPath x).trans (asPath y)) (H.apply_one x) (G.apply_one x)
  · exact congrArg₂ (fun x y : loops Y => (asPath x).trans (asPath y)) (H.eq_fst t hx) (G.eq_fst t hx)

def sumClass (a b : Spaces.Classes X (loops Y)) : Spaces.Classes X (loops Y) :=
  Quotient.liftOn₂ a b (fun g k => cls (join g k))
    (fun _ _ _ _ h i => join_congr (Quotient.sound h) (Quotient.sound i))

lemma sum_post (p : BasedMap Y Z) (a b : Spaces.Classes X (loops Y)) :
    post (loopMap p) X (sumClass a b) =
      sumClass (post (loopMap p) X a) (post (loopMap p) X b) := by
  obtain ⟨g,rfl⟩ := Quotient.exists_rep a
  obtain ⟨k,rfl⟩ := Quotient.exists_rep b
  apply congrArg (cls (X := X) (Y := loops Z))
  apply BasedMap.ext
  intro x
  apply loop_ext
  intro t
  change p (((asPath (g x)).trans (asPath (k x))) t) =
    ((asPath (loopMap p (g x))).trans (asPath (loopMap p (k x)))) t
  simp only [Path.trans_apply]
  split <;> rfl

lemma weakPost (C : Spaces.basedCells X) (f : BasedMap Y Z)
    (hf : P202Specs.Topology.IsWeakHomotopyEquivalence f.hom) :
    Function.Bijective (post f X) := by
  let : CWStructure X := C.val
  have hx : X.point ∈ skeleton X 0 := by
    obtain ⟨e,he⟩ := C.property
    exact Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by simp, Set.mem_iUnion.mpr ⟨e,he⟩⟩⟩
  obtain ⟨A,hA⟩ := C2_3.vertexPair X.point hx
  constructor
  · intro a b
    obtain ⟨g,rfl⟩ := Quotient.exists_rep a
    obtain ⟨k,rfl⟩ := Quotient.exists_rep b
    intro he
    apply Quotient.sound
    change g.hom.HomotopicRel k.hom {X.point}
    rw [← hA]
    apply HWeakLift.reflectRel f.hom hf A
    · rw [hA]
      rintro _ (rfl : _ = X.point)
      exact g.point_eq.trans k.point_eq.symm
    · rw [hA]
      exact Quotient.exact he
  · intro a
    obtain ⟨g,rfl⟩ := Quotient.exists_rep a
    have mem (z : A) : z.val = X.point := hA.le z.property
    obtain ⟨k,hk,H⟩ := HWeakLift.lift f.hom hf X A g.hom (ContinuousMap.const _ Y.point)
      (fun z => f.point_eq.trans ((congrArg g (mem z)).trans g.point_eq).symm)
    refine ⟨cls ⟨k,hk ⟨X.point,hA.ge rfl⟩⟩,Quotient.sound ?_⟩
    rw [hA] at H
    exact H.symm
end

open private loopMap_higher_bijective loopMap_basedPiMap_bijective stageMap isIso_iff_of_square from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

def Positive (E : Seq.{0}) : Prop := ∀ k, 0 < k →
  P202Specs.Topology.IsWeakHomotopyEquivalence (adjoint (E.obj.structureMap k)).hom

/-- Only nonnegative stable groups enter the derived zeroth space. -/
lemma loopWeak {E F : Seq.{0}} (f : E ⟶ F) (he : Positive E) (hf : Positive F)
    (h : ∀ n : ℕ, IsIso ((π n).map f)) :
    P202Specs.Topology.IsWeakHomotopyEquivalence (onZero f).hom := by
  have levelTwo (d : ℕ) : Function.Bijective (basedPiMap (f.hom.level 2) (d+2)) := by
    let i := 2 - tailStart d
    have hi : tailStart d + i = 2 := by unfold i tailStart; omega
    have hd : excessDegree d + i = d := by unfold i excessDegree tailStart; omega
    let τ := stablePiNatTrans f.hom d
    have hE := ConnectiveK.stable_ι E.obj he d i (by omega)
    have hF := ConnectiveK.stable_ι F.obj hf d i (by omega)
    have ha : IsIso (τ.app i) :=
      (isIso_iff_of_square _ _ (colimit.ι _ i) (colimit.ι _ i) (ι_colimMap τ i).symm).2 (h d)
    change IsIso (stageMap f.hom (tailStart d + i) (excessDegree d + i)) at ha
    rw [hi,hd] at ha
    exact (ConcreteCategory.isIso_iff_bijective _).mp ha
  have bij (d : ℕ) : Function.Bijective (basedPiMap (onZero f) d) := by
    apply loopMap_basedPiMap_bijective
    let a (G : Seq.{0}) (hg : Positive G) := KuStableProduct.stepEquiv G.obj hg 1 (d+1) (by decide)
    have eq : a F hf ∘ basedPiMap (f.hom.level 1) (d+1) =
        basedPiMap (f.hom.level 2) (d+2) ∘ a E he := by
      funext x
      refine Quotient.inductionOn x fun u => ?_
      apply congrArg Quotient.mk'
      apply GenLoop.ext
      intro v
      exact (f.hom.commute 1 (v (Fin.last _)) (u (Fin.init v))).symm
    apply ((a F hf).bijective.of_comp_iff' _).mp
    rw [eq]
    exact (levelTwo d).comp (a E he).bijective
  refine ⟨?_,fun d p => loopMap_higher_bijective _ d p (bij _)⟩
  let A := HomotopyGroup.pi0EquivZerothHomotopy (X := zeroModel E) (x := (zeroModel E).point)
  let C := HomotopyGroup.pi0EquivZerothHomotopy (X := zeroModel F) (x := (zeroModel F).point)
  have eq : P202Specs.Topology.componentMap (onZero f).hom ∘ A = C ∘ basedPiMap (onZero f) 0 := by
    funext x
    exact Quotient.inductionOn x fun _ => rfl
  apply (A.bijective.of_comp_iff _).mp
  rw [eq]
  exact C.bijective.comp (bij 0)

variable {K : Connective} {U : Inversion K}

lemma bridge (inc : Inclusion U) : Nonempty (Bridge U) := by
  obtain ⟨Q,η,h⟩ := spectrification.{0}
  have pos (E) : Positive (Q.obj E) := fun k _ => (h E).1 k
  have lifted {E F : Seq.{0}} (g : E ⟶ F) (hg : ∀ n : ℕ, IsIso ((π n).map g)) :
      P202Specs.Topology.IsWeakHomotopyEquivalence (onZero (Q.map g)).hom := by
    apply loopWeak _ (pos _) (pos _)
    intro n
    have i (A) : IsIso ((π n).map (η.app A)) := (h A).2 n
    exact (isIso_iff_of_square ((π n).map g) _ ((π n).map (η.app E)) ((π n).map (η.app F))
      (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg (π n).map (η.naturality g))).mp (hg n)
  obtain ⟨_,j,g,ev,hg,_⟩ := inc
  exact ⟨⟨Q,η,fun E => (h E).1,fun E => (h E).2,g,ev,
    loopWeak _ K.pos (pos _) (fun n => (h _).2 n),lifted g (fun n => hg n),lifted U.j j⟩⟩

lemma vertex {X : BasedSpace.{0}} (hx : FiniteBased X) : StableGrass.Vertex X.point := by
  obtain ⟨hc,⟨C⟩⟩ := hx
  let : CWStructure X := C.val
  obtain ⟨A,ha,hA⟩ := Cellular.compactSubset (Set.univ : Set X) isCompact_univ
  refine ⟨C.val,Set.finite_univ_iff.mp (ha.subset ?_),C.property⟩
  intro d _
  let z : OpenDisk d.1 := ⟨0,by simp⟩
  let x := interiorMap X d.1 d.2 z
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp (hA (Set.mem_univ x))
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp h
  have eq : d = ⟨n,c.val⟩ := by
    by_contra ne
    exact Set.disjoint_left.mp (CWStructure.disjoint_interiors (Set.mem_univ d)
      (Set.mem_univ ⟨n,c.val⟩) ne) ⟨z,rfl⟩ hc
  rw [eq]
  exact c.property

lemma quotientCells {X : Type} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X)
    (a : A) (Y : BasedSpace.{0}) (q : X → Y) (hq : HCWQuotient.Presents A.carrier q)
    (hp : q a.val = Y.point) : Nonempty (Spaces.basedCells Y) := by
  obtain ⟨D,e,he,_⟩ := HCWQuotient.quotient A a q hq
  let : CWStructure Y := D
  exact ⟨⟨D,e 0 (.inl ⟨rfl⟩),⟨0,by simp⟩,(he _).trans hp⟩⟩

lemma pairs (X : Type) [TopologicalSpace X] [CompactSpace X] [CWStructure X]
    (A : Subcomplex X) (h : IsClosed A.carrier) : FiniteBased (pairSpace A.carrier h) := by
  classical
  unfold pairSpace
  split
  next hn =>
    let q := Quot.mk (collapseRel (· ∈ A.carrier))
    refine ⟨inferInstanceAs (CompactSpace (Quot (collapseRel (· ∈ A.carrier)))),
      quotientCells A ⟨hn.choose,hn.choose_spec⟩ _ q ⟨isQuotientMap_quot_mk,?_⟩ rfl⟩
    intro x y
    constructor
    · let p : Quot (collapseRel (· ∈ A.carrier)) → HCWQuotient.Collapse A.carrier :=
        Quot.lift (HCWQuotient.proj A.carrier) (fun _ _ h => Quotient.sound (Or.inr h))
      exact fun e => Quotient.exact (s := HCWQuotient.rel A.carrier) (congrArg p e)
    · rintro (rfl|e)
      · rfl
      exact Quot.sound e
  next =>
    obtain ⟨C,hc⟩ := JointTopology.Bundles.LineClass.plusCW X
    let : CWStructure (X ⊕ Unit) := C
    obtain ⟨V,hV⟩ := C2_3.vertexPair _ hc
    let e : Unit ≃ₜ PUnit.{1} := ⟨Equiv.ofUnique _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
    let q := Homeomorph.sumCongr (Homeomorph.refl X) e
    refine ⟨inferInstanceAs (CompactSpace (X ⊕ PUnit.{1})),
      quotientCells V ⟨_,hV.ge rfl⟩ _ q ⟨q.isQuotientMap,?_⟩ rfl⟩
    intro x y
    rw [hV]
    refine (q.injective.eq_iff).trans ?_
    exact ⟨Or.inl,fun t => t.elim id (fun s => s.1.trans s.2.symm)⟩

lemma classify {X : BasedSpace.{0}} (hx : FiniteBased X) (K : Connective) :
    ∃ e : reduced ℂ X ≃ Spaces.Classes X D,
      (∀ a (g : BasedMap X D), K.B X a.val g.hom → e a = cls g) ∧
      ∀ a b, e (a+b) = sumClass (e a) (e b) := by
  have hv := vertex hx
  let := hx.1
  let : T2Space X := hx.2.some.val.hausdorff
  have fin : StableGrass.FinCW X := by
    obtain ⟨c,h,_⟩ := hv
    exact ⟨c,h⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := K.comparison
  obtain ⟨_,all,_,_,_,add,_,based⟩ := (H X fin).2.2
  obtain ⟨ex,zero,eq⟩ := based X.point hv
  have rep (a : reduced ℂ X) : ∃ g : BasedMap X D, K.B X a.val g.hom := by
    obtain ⟨g,h,p⟩ := ex a
    exact ⟨⟨g,p⟩,h⟩
  choose g hg using rep
  let v := fun a => cls (g a)
  have calcEq (a : reduced ℂ X) (k : BasedMap X D) (hk : K.B X a.val k.hom) : v a = cls k :=
    Quotient.sound ((eq _ _ _ _ (hg a) hk (g a).point_eq k.point_eq).mp rfl)
  have bij : Function.Bijective v := by
    constructor
    · intro a b h
      exact Subtype.ext ((eq _ _ _ _ (hg a) (hg b) (g a).point_eq (g b).point_eq).mpr
        (Quotient.exact h))
    · intro z
      obtain ⟨k,rfl⟩ := Quotient.exists_rep z
      obtain ⟨a,ha⟩ := all k.hom
      exact ⟨⟨a,zero _ _ ha k.point_eq⟩,calcEq _ k ha⟩
  exact ⟨Equiv.ofBijective v bij,calcEq,fun a b => calcEq (a+b) (join (g a) (g b))
    (add _ _ _ _ (hg a) (hg b) _ (fun _ => rfl))⟩

lemma identify (B : Bridge U) {X : BasedSpace.{0}} (hx : FiniteBased X) :
    ∃ e : reduced ℂ X ≃ Spaces.Classes X (target B), Identifies B X e := by
  obtain ⟨e,he,add⟩ := classify hx K
  let f := Equiv.ofBijective _ (weakPost hx.2.some _ B.first)
  let g := Equiv.ofBijective _ (weakPost hx.2.some _ B.back)
  let k := Equiv.ofBijective _ (weakPost hx.2.some _ B.forward)
  let v := (e.trans f).trans g.symm
  have hv (a b) : v (a+b) = sumClass (v a) (v b) := by
    apply g.injective
    have inv (c) : g (v c) = f (e c) := g.apply_symm_apply _
    rw [inv,add]
    exact (sum_post _ _ _).trans ((congrArg₂ sumClass (inv a).symm (inv b).symm).trans (sum_post _ _ _).symm)
  refine ⟨v.trans k,?_,?_⟩
  · intro a l hl b hb
    change k (g.symm (f (e a))) = k b
    rw [he _ _ hl]
    exact congrArg k (g.symm_apply_eq.mpr hb.symm)
  · intro a b l m n hl hm hn
    have eq : n = join l m := BasedMap.ext fun x => hn x
    change k (v a) = _ at hl
    change k (v b) = _ at hm
    change k (v (a+b)) = _
    rw [hv,eq]
    exact (sum_post _ _ _).trans (congrArg₂ sumClass hl hm)

lemma stable (adj : TriangleSpec.adjunction.{0}) (B : Bridge U)
    {X : BasedSpace.{0}} (hx : FiniteBased X) : PeriodicSpec.Stable B X := by
  obtain ⟨cx,ha⟩ := adj X hx.2.some
  obtain ⟨v,hv⟩ := ha (B.Q.obj U.Z) (B.omega _)
  let p := adjoint ((B.Q.obj U.Z).obj.structureMap 0)
  let a := Equiv.ofBijective (post p X) (weakPost hx.2.some p (B.omega _ 0))
  have hi : IsIso (L.map (B.η.app U.Z)) :=
    convenientStableEquivalence.Q_inverts _ (B.stable _)
  let e := asIso (L.map (B.η.app U.Z))
  refine ⟨cx,(a.symm.trans v).trans ((Iso.refl _).homCongr e.symm),?_⟩
  intro g
  change (𝟙 _ ≫ v (a.symm (a (cls g))) ≫ e.inv) ≫ e.hom = _
  rw [a.symm_apply_apply,Category.id_comp]
  erw [Category.assoc,e.inv_hom_id,Category.comp_id]
  exact hv g

lemma suspendedFinite {X : BasedSpace.{0}} (hx : FiniteBased X) (m : ℕ) :
    FiniteBased (suspended m X) := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [suspended,Function.iterate_succ_apply']
      let Y := suspended m X
      let : CompactSpace Y := ih.1
      exact ⟨inferInstanceAs (CompactSpace (Quot (collapseRel
        (fun p : I × Y => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = Y.point)))),
        ⟨(FiniteMaps.suspCells ih.2.some).choose⟩⟩

lemma degrees (B : Bridge U) : Degrees B := by
  intro X hx q j n _
  exact ⟨stable Triangles.adjunction B (suspendedFinite hx n),identify B (suspendedFinite hx n)⟩

open JointGeometry.StableExact.Specs (convenientSuspension)
open IndexGeometry.TOP05.Sequential (suspensionSpectrumOf)
open private forwardShift_convenientShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

section
variable (Z : Seq.{0})
/-- Realize even shifts by repeated use of the actual Bott isomorphism. -/
lemma evenShift (hs : TriangleSpec.suspensionEquivalence.{0}) (P : Period)
    (b : L.obj Z ≅ P.R.functor.obj (L.obj Z)) (j : ℕ) :
    Nonempty (L.obj (convenientShift (2*j) Z) ≅ L.obj Z) := by
  obtain ⟨E,⟨s⟩,⟨t⟩⟩ := hs
  let two (W : Seq.{0}) : L.obj (Second.obj W) ≅ E.functor.obj (E.functor.obj (L.obj W)) :=
    t.app (T.obj W) ≪≫ E.functor.mapIso (t.app W)
  let d : L.obj (Second.obj Z) ≅ L.obj Z :=
    two Z ≪≫ (E.functor.mapIso (s.app Z)).symm ≪≫ (s.app (S.obj Z)).symm ≪≫
      P.desusp.some.app Z ≪≫ P.R.inverse.mapIso b ≪≫ P.R.unitIso.symm.app (L.obj Z)
  induction j with
  | zero =>
    rw [Nat.cast_zero,mul_zero]
    exact ⟨Iso.refl _⟩
  | succ j ih =>
    let W := convenientShift (2*j) Z
    have eq : Second.obj W = convenientShift (2*((j+1 : ℕ) : ℤ)) Z := by
      change T.obj (T.obj (convenientShift (2*j) Z)) = _
      rw [forwardShift_convenientShift,forwardShift_convenientShift]
      congr 1
    exact ⟨L.mapIso (eqToIso eq.symm) ≪≫ two W ≪≫ E.functor.mapIso (E.functor.mapIso ih.some)
      ≪≫ (two Z).symm ≪≫ d⟩

variable [Preadditive CentralSpec.Periodic.Cat]
abbrev co (W : Seq.{0}) (q : ℤ) := L.obj W ⟶ L.obj (convenientShift q Z)

def changeSource {A B C : CentralSpec.Periodic.Cat} (e : A ≅ B) : (B ⟶ C) ≃+ (A ⟶ C) where
  toEquiv := e.symm.homCongr (Iso.refl C)
  map_add' := by intros; simp [Iso.homCongr_apply,Preadditive.comp_add]

def changeTarget {A B C : CentralSpec.Periodic.Cat} (e : B ≅ C) : (A ⟶ B) ≃+ (A ⟶ C) where
  toEquiv := (Iso.refl A).homCongr e
  map_add' := by intros; simp [Iso.homCongr_apply,Preadditive.add_comp]

lemma regrade (hs : TriangleSpec.suspensionEquivalence.{0}) (hc : TriangleSpec.freeCofiber.{0})
    (shift : ∀ W q, co Z W q ≃+ co Z (convenientSuspension W) (q+1))
    (P : Period) (b : L.obj Z ≅ P.R.functor.obj (L.obj Z)) : Regrading Z := by
  intro X hx q j n hn
  have iter (m : ℕ) : ∃ hy : IsCGWH (suspended m X),
      Nonempty (co Z (suspensionSpectrumOf ⟨X,hx⟩) q ≃+
        co Z (suspensionSpectrumOf ⟨suspended m X,hy⟩) (q+m)) := by
    induction m with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      exact ⟨hx,⟨AddEquiv.refl _⟩⟩
    | succ m ih =>
      obtain ⟨hy,⟨e⟩⟩ := ih
      let Y : Spaces.Objects := ⟨suspended m X,hy⟩
      obtain ⟨_,_,_,i,_⟩ := hc (X := Y) (Y := Y) (.id _)
      rw [suspended,Function.iterate_succ_apply',Nat.cast_succ,← add_assoc]
      exact ⟨suspension_isCGWH _ hy,⟨(e.trans (shift _ _)).trans (changeSource (L.mapIso i))⟩⟩
  obtain ⟨hy,⟨e⟩⟩ := iter n
  rw [hn] at e
  exact ⟨hy,⟨e.trans (changeTarget (evenShift Z hs P b j).some)⟩⟩
end

open JointGeometry.StableExact.Biproducts
open private concatenate concatenate_comp concatenate_identity_constant
  concatenate_constant_identity suspendedSummands_hom_ext rawSummand suspendedWedgeDesc
  suspendedWedgeDesc_fac shiftComparison concatenateLevel_mk from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Additivity
open private rawConvenientWedge from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

section
variable [Preadditive CentralSpec.Periodic.Cat] {E F : Seq.{0}}

/-- The two retractions of the suspended wedge split its identity.
The pinch followed by either retraction is the identity in the localization. -/
lemma concatCW (hc : HasCWStructure E.obj) (f g : S.obj E ⟶ F) :
    L.map (concatenate f g) = L.map f + L.map g := by
  let C := fun _ : Bool => E
  let i (b : Bool) := S.map (rawSummand C b)
  let p (b : Bool) : S.obj (rawConvenientWedge C) ⟶ S.obj E :=
    suspendedWedgeDesc (E := C) (fun c => if c = b then 𝟙 _ else constantConvenientMap _ _)
  let r := suspendedWedgeDesc (E := C) (F := F) (fun c => if c then g else f)
  have ip (a b : Bool) : i a ≫ p b =
      if a = b then 𝟙 (S.obj E) else constantConvenientMap _ _ :=
    suspendedWedgeDesc_fac _ a
  have ir (a : Bool) : i a ≫ r = if a then g else f := suspendedWedgeDesc_fac _ a
  have desc : L.map r = L.map (p false) ≫ L.map f + L.map (p true) ≫ L.map g := by
    apply suspendedSummands_hom_ext C (fun _ => hc)
    intro a
    change L.map (i a) ≫ _ = L.map (i a) ≫ _
    rw [Preadditive.comp_add,← Category.assoc,← Category.assoc,← L.map_comp,← L.map_comp (i a) (p false),
      ← L.map_comp (i a) (p true),ip,ip,ir]
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false] <;>
      erw [L.map_id,localizationMap_constant] <;> simp
  let u := concatenate (i false) (i true)
  have left : L.map u ≫ L.map (p false) = 𝟙 _ := by
    rw [← L.map_comp,concatenate_comp,ip,ip,ite_eq_left rfl,ite_eq_right (by decide)]
    exact concatenate_identity_constant E
  have right : L.map u ≫ L.map (p true) = 𝟙 _ := by
    rw [← L.map_comp,concatenate_comp,ip,ip,ite_eq_right (by decide),ite_eq_left rfl]
    exact concatenate_constant_identity E
  have ur : u ≫ r = concatenate f g := by
    rw [concatenate_comp,ir,ir]
    rfl
  rw [← ur,L.map_comp,desc,Preadditive.comp_add,← Category.assoc,← Category.assoc,left,right,
    Category.id_comp,Category.id_comp]

lemma concatAdd (f g : S.obj E ⟶ F) : L.map (concatenate f g) = L.map f + L.map g := by
  obtain ⟨C,q,hc,_,hq⟩ := JointGeometry.CWReplacement.cwReplacement E
  have hi : IsIso (L.map q) := convenientStableEquivalence.Q_inverts _ hq
  have hj : IsIso (L.map (S.map q)) := by
    have h := shiftComparison.hom.naturality q
    have : IsIso (L.map (S.map q) ≫ shiftComparison.hom.app E) := by
      erw [h]
      change IsIso (_ ≫ stableShiftEquivalence.functor.map (L.map q))
      infer_instance
    exact IsIso.of_isIso_comp_right _ (shiftComparison.hom.app E)
  have eq : S.map q ≫ concatenate f g = concatenate (S.map q ≫ f) (S.map q ≫ g) := by
    apply ObjectProperty.hom_ext convenientStages
    apply SpectrumMap.ext
    intro n z
    refine Quot.inductionOn z ?_
    rintro ⟨t,x⟩
    rfl
  apply (cancel_epi (L.map (S.map q))).mp
  rw [Preadditive.comp_add,← L.map_comp,← L.map_comp,← L.map_comp,eq,concatCW hc]
end

open JointGeometry.EMSpaces (suspensionAdjoint suspensionLoopHomotopyEquiv)
open JointGeometry.StableModels.Specs (suspensionSpectrumExtension)
open private concatenateLevel firstHalf secondHalf from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Additivity

section
variable {X : BasedSpace.{0}} {hx : IsCGWH X} {W : Seq.{0}}
abbrev freeX (X : BasedSpace.{0}) (hx : IsCGWH X) := suspensionSpectrumOf ⟨X,hx⟩
abbrev SuspIso (X : BasedSpace.{0}) (hx : IsCGWH X) :=
  freeX (suspension X) (suspension_isCGWH X hx) ≅ S.obj (freeX X hx)

def extend (g : BasedMap X (loops (W.obj.stage 0))) :
    freeX (suspension X) (suspension_isCGWH X hx) ⟶ W :=
  ⟨suspensionSpectrumExtension (suspensionAdjoint g)⟩

lemma sumExtend (i : SuspIso X hx) (hi : ∀ x, i.hom.hom.level 0 x = x)
    (g k : BasedMap X (loops (W.obj.stage 0))) :
    i.inv ≫ extend (hx := hx) (W := W) (join g k) =
      concatenate (i.inv ≫ extend (hx := hx) (W := W) g) (i.inv ≫ extend (hx := hx) (W := W) k) := by
  have back (x : suspension X) : i.inv.hom.level 0 x = x := by
    have h := congrArg (fun f => f.hom.level 0 x) i.hom_inv_id
    change i.inv.hom.level 0 (i.hom.hom.level 0 x) = x at h
    erw [hi] at h
    exact h
  apply (cancel_epi i.hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply ObjectProperty.hom_ext convenientStages
  apply (suspensionSpectrumStrictAdjunction (suspension X) W.obj).injective
  apply BasedMap.ext
  intro z
  change suspensionAdjoint (join g k) z =
    concatenateLevel ((i.inv ≫ extend (hx := hx) (W := W) g).hom.level 0)
      ((i.inv ≫ extend (hx := hx) (W := W) k).hom.level 0) (i.hom.hom.level 0 z)
  erw [hi]
  refine Quot.inductionOn z ?_
  rintro ⟨t,x⟩
  change ((asPath (g x)).trans (asPath (k x))) t = concatenateLevel _ _ (suspMk X t x)
  erw [concatenateLevel_mk]
  change _ = if 2*(t : ℝ) ≤ 1 then
    suspensionAdjoint g (i.inv.hom.level 0 (suspMk X (firstHalf t) x)) else
    suspensionAdjoint k (i.inv.hom.level 0 (suspMk X (secondHalf t) x))
  erw [back,back,Path.trans_apply]
  split_ifs with a b b
  · have e : firstHalf t = ⟨2*t,by constructor <;> linarith [t.property.1]⟩ :=
      Set.projIcc_of_mem zero_le_one (by constructor <;> linarith [t.property.1])
    rw [e]
    rfl
  · exfalso; linarith
  · exfalso; linarith
  · have e : secondHalf t = ⟨2*t-1,by constructor <;> linarith [t.property.2]⟩ :=
      Set.projIcc_of_mem zero_le_one (by constructor <;> linarith [t.property.2])
    rw [e]
    rfl
end

section
variable [Preadditive CentralSpec.Periodic.Cat]

/-- Extend adjoint representatives from the suspension spectrum. Under this
bijection loop concatenation becomes stable addition. -/
lemma additiveLoopWithFormula (adj : TriangleSpec.adjunction.{0}) (hc : TriangleSpec.freeCofiber.{0})
    {X : BasedSpace.{0}} (hx : IsCGWH X) (cells : Spaces.basedCells (suspension X))
    (W : Seq.{0}) (hw : Sequential.isOmegaSpectrum W) :
    ∃ a : Spaces.Classes X (loops (W.obj.stage 0)) ≃
        (L.obj (S.obj (freeX X hx)) ⟶ L.obj W),
      (∀ g k, a (sumClass g k) = a g + a k) ∧
      ∃ i : SuspIso X hx, ∀ g, a (cls g) = L.map (i.inv ≫ extend (hx := hx) (W := W) g) := by
  obtain ⟨_,_,_,i,_,hi,_⟩ := hc (X := ⟨X,hx⟩) (Y := ⟨X,hx⟩) (.id _)
  obtain ⟨_,h⟩ := adj _ cells
  obtain ⟨u,hu⟩ := h W hw
  let a := ((suspensionLoopHomotopyEquiv X (W.obj.stage 0)).symm.trans u).trans
    ((L.mapIso i).homCongr (Iso.refl _))
  have val (g : BasedMap X (loops (W.obj.stage 0))) :
      a (cls g) = L.map (i.inv ≫ extend (hx := hx) (W := W) g) := by
    change (L.map i.inv ≫ u (cls (suspensionAdjoint g)) ≫ 𝟙 _) = _
    erw [Category.comp_id,hu,L.map_comp]
    rfl
  refine ⟨a,?_,i,val⟩
  intro g k
  obtain ⟨g,rfl⟩ := Quotient.exists_rep g
  obtain ⟨k,rfl⟩ := Quotient.exists_rep k
  change a (cls (join g k)) = a (cls g) + a (cls k)
  erw [val,val,val,sumExtend (hx := hx) (W := W) i hi,concatAdd]
  rfl

lemma additiveLoop (adj : TriangleSpec.adjunction.{0}) (hc : TriangleSpec.freeCofiber.{0})
    {X : BasedSpace.{0}} (hx : IsCGWH X) (cells : Spaces.basedCells (suspension X))
    (W : Seq.{0}) (hw : Sequential.isOmegaSpectrum W) :
    ∃ a : Spaces.Classes X (loops (W.obj.stage 0)) ≃
        (L.obj (S.obj (freeX X hx)) ⟶ L.obj W),
      ∀ g k, a (sumClass g k) = a g + a k := by
  obtain ⟨a,ha,_⟩ := additiveLoopWithFormula adj hc hx cells W hw
  exact ⟨a,ha⟩

abbrev ShiftLaw := ∀ (W Z : Seq.{0}) q, co Z W q ≃+ co Z (convenientSuspension W) (q+1)

lemma bundleStable (adj : TriangleSpec.adjunction.{0}) (hc : TriangleSpec.freeCofiber.{0})
    (s : ShiftLaw) (B : Bridge U) {X : BasedSpace.{0}} (hx : FiniteBased X)
    (cg : IsCGWH X) (cells : Spaces.basedCells (suspension X)) :
    Nonempty (reduced ℂ X ≃+ (L.obj (freeX X cg) ⟶ L.obj U.Z)) := by
  let W := B.Q.obj U.Z
  have ho : Sequential.isOmegaSpectrum (T.obj W) := fun n => (B.omega _ (n+1))
  obtain ⟨a,ha⟩ := additiveLoop adj hc cg cells (T.obj W) ho
  obtain ⟨e,_,he⟩ := identify B hx
  let v : reduced ℂ X ≃+ (L.obj (S.obj (freeX X cg)) ⟶ L.obj (T.obj W)) :=
    { toEquiv := e.trans a
      map_add' := by
        intro x y
        obtain ⟨g,hg⟩ := Quotient.exists_rep (e x)
        obtain ⟨k,hk⟩ := Quotient.exists_rep (e y)
        have eq : e (x+y) = sumClass (e x) (e y) := by
          rw [← hg,← hk]
          exact he x y g k (join g k) hg.symm hk.symm (fun _ => rfl)
        change a (e (x+y)) = a (e x) + a (e y)
        rw [eq]
        exact ha _ _ }
  have hi : IsIso (L.map (B.η.app U.Z)) :=
    convenientStableEquivalence.Q_inverts _ (B.stable _)
  exact ⟨(v.trans (s (freeX X cg) W 0).symm).trans (changeTarget (asIso (L.map (B.η.app U.Z))).symm)⟩
end

lemma groups [Preadditive CentralSpec.Periodic.Cat] (s : ShiftLaw) (B : Bridge U)
    (r : Regrading U.Z) : Groups U.Z := by
  intro X hx q j n hn
  obtain ⟨cg,_⟩ := Triangles.adjunction X hx.2.some
  obtain ⟨hy,⟨e⟩⟩ := r X cg q j n hn
  have fin := suspendedFinite hx n
  obtain ⟨a⟩ := bundleStable Triangles.adjunction Triangles.freeCofiber s B fin hy
    (FiniteMaps.suspCells fin.2.some).choose
  exact ⟨cg,⟨a.trans e.symm⟩⟩

theorem localization : PeriodicSpec.result := by
  obtain ⟨p,s,_⟩ := JointGeometry.StableExact.representedCofiberExact.{0}
  let := p
  obtain ⟨K,cl,P,y,f,a,U,V,F,G,w,v,can,bott,sign,laur,_,comp,_⟩ := CentralLocalization.result.2
  obtain ⟨B⟩ := bridge laur.2.1
  obtain ⟨t,ht,ext⟩ := K.tensor
  have r : Regrading U.Z := by
    obtain ⟨_,_,b,_⟩ := comp
    exact regrade U.Z Triangles.suspensionEquivalence Triangles.freeCofiber (fun W => s W U.Z) P b
  exact ⟨p,K,U,cl,P,y,f,a,F,w,B,t,can,bott,sign,laur,comp,ht,ext,
    (BottProduct.bott t ht).1,degrees B,r,groups s B r,pairs⟩


open private cohomologySuspensionAddEquiv cohomologySuspensionAddEquiv_natural from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
section
variable {X Y : BasedSpace.{0}}
lemma tower_eq (X : BasedSpace.{0}) (n : ℕ) : tower X n = suspended n X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,ih]; unfold suspended; rw [Function.iterate_succ_apply']

lemma fin (hx : FiniteBased X) (n : ℕ) : FiniteBased (tower X n) :=
  tower_eq X n ▸ suspendedFinite hx n

lemma rep (hx : FiniteBased X) (K : Connective) (a : reduced ℂ X) :
    ∃ g : BasedMap X D, K.B X a.val g.hom := by
  let := hx.1
  let : T2Space X := hx.2.some.val.hausdorff
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := K.comparison
  obtain ⟨c,h,_⟩ := vertex hx
  obtain ⟨g,hg,e⟩ := ((H X ⟨c,h⟩).2.2.2.2.2.2.2.2.2 X.point (vertex hx)).1 a
  exact ⟨⟨g,e⟩,hg⟩

lemma prePost {V W : BasedSpace.{0}} (g : BasedMap X Y) (f : BasedMap V W) (b : Spaces.Classes Y V) :
    post f X (CofiberSpec.pull g V b) = CofiberSpec.pull g W (post f Y b) :=
  Quotient.inductionOn b fun _ => rfl

lemma natural_id (B : Bridge U) (hx : FiniteBased X) (hy : FiniteBased Y)
    {u v} (hu : Identifies B X u) (hv : Identifies B Y v)
    (g : BasedMap X Y) (b : reduced ℂ Y) (a : reduced ℂ X) (h : Pull g b a) :
    u a = CofiberSpec.pull g _ (v b) := by
  let := hx.1
  let := hy.1
  let : T2Space X := hx.2.some.val.hausdorff
  let : T2Space Y := hy.2.some.val.hausdorff
  obtain ⟨p,hp,eq⟩ := h
  obtain ⟨k,hk⟩ := rep hy K b
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := K.comparison
  obtain ⟨c,hc,_⟩ := vertex hx
  obtain ⟨d,hd,_⟩ := vertex hy
  obtain ⟨_,_,_,_,_,_,pull,_⟩ := (H Y ⟨d,hd⟩).2.2
  have hkg := pull X ⟨c,hc⟩ g.hom p hp b.val k.hom hk
  rw [eq] at hkg
  obtain ⟨z,hz⟩ := (weakPost hy.2.some _ B.back).2
    (post (onZero (B.η.app (spectrum K.a K.v))) Y (cls k))
  rw [hv.1 b k hk z hz,← prePost]
  apply hu.1 a (k.comp g) hkg
  rw [prePost,hz,← prePost]
  rfl

abbrev fm (cx : IsCGWH X) (cy : IsCGWH Y) (g : BasedMap X Y) :=
  freeMap (X := ⟨X,cx⟩) (Y := ⟨Y,cy⟩) g

variable [Preadditive CentralSpec.Periodic.Cat] [stableShiftEquivalence.{0}.functor.Additive]
abbrev αT := stableShiftEquivalence_forward.{0}.some

def shiftHom {V W : Seq.{0}} (a : L.obj V ⟶ L.obj W) :
    L.obj (T.obj V) ⟶ L.obj (T.obj W) :=
  (αT.app V).hom ≫ stableShiftEquivalence.functor.map a ≫ (αT.app W).inv

omit [Preadditive CentralSpec.Periodic.Cat] [stableShiftEquivalence.functor.Additive] in
lemma shiftHom_map {V W : Seq.{0}} (a : V ⟶ W) :
    shiftHom (L.map a) = L.map (T.map a) := by
  unfold shiftHom
  rw [← Category.assoc]
  have h : (αT.app V).hom ≫ stableShiftEquivalence.functor.map (L.map a) =
      L.map (T.map a) ≫ (αT.app W).hom := (αT.hom.naturality a).symm
  rw [h,Category.assoc,Iso.hom_inv_id,Category.comp_id]

/-- Test the *specified* extension after forward shift and restriction
to the free spectrum on the suspension. On representatives this is exactly
the adjoint extension, so the test is injective and detects addition. -/
lemma stableAdd (adj : TriangleSpec.adjunction.{0}) (hc : TriangleSpec.freeCofiber.{0})
    (B : Bridge U) (hx : FiniteBased X) (cx : IsCGWH X) :
    ∃ e : Spaces.Classes X (target B) ≃ (L.obj (Free X cx) ⟶ L.obj U.Z),
      (∀ g : BasedMap X ((B.Q.obj U.Z).obj.stage 0),
        e (post (adjoint ((B.Q.obj U.Z).obj.structureMap 0)) X (cls g)) ≫ L.map (B.η.app U.Z) =
          L.map ⟨suspensionSpectrumExtension g⟩) ∧
      ∀ x y, e (sumClass x y) = e x + e y := by
  let W := B.Q.obj U.Z
  let η := L.map (B.η.app U.Z)
  let A := Free X cx
  let p := adjoint (W.obj.structureMap 0)
  obtain ⟨_,e,he⟩ := stable adj B hx
  have ho : Sequential.isOmegaSpectrum (T.obj W) := fun n => B.omega _ (n+1)
  obtain ⟨u,hu,i,hi⟩ := additiveLoopWithFormula adj hc cx (fin hx 1).2.some (T.obj W) ho
  let j : Free (suspension X) (suspension_isCGWH _ cx) ⟶ T.obj A :=
    ⟨suspensionSpectrumExtension (.id _)⟩
  let test := fun f : L.obj A ⟶ L.obj U.Z =>
    L.map (i.inv ≫ j) ≫ shiftHom (f ≫ η)
  have val (x : Spaces.Classes X (target B)) : test (e x) = u x := by
    obtain ⟨y,rfl⟩ := (weakPost hx.2.some p (B.omega _ 0)).2 x
    obtain ⟨g,rfl⟩ := Quotient.exists_rep y
    let f : A ⟶ W := ⟨suspensionSpectrumExtension g⟩
    have eq : e (post p X (cls g)) ≫ η = L.map f := he g
    change L.map _ ≫ shiftHom (e (post p X (cls g)) ≫ η) = u (cls (p.comp g))
    erw [eq,shiftHom_map,← L.map_comp,hi,Category.assoc]
    apply congrArg L.map
    apply congrArg (i.inv ≫ ·)
    apply ObjectProperty.hom_ext convenientStages
    apply (suspensionSpectrumStrictAdjunction _ _).injective
    apply BasedMap.ext
    intro z
    exact Quot.inductionOn z fun _ => rfl
  have inj : Function.Injective test := by
    intro x y h
    obtain ⟨b,rfl⟩ := e.surjective x
    obtain ⟨c,rfl⟩ := e.surjective y
    exact congrArg e (u.injective ((val b).symm.trans (h.trans (val c))))
  refine ⟨e,he,fun x y => inj ?_⟩
  erw [val,hu,← val,← val]
  simp only [test,shiftHom,Preadditive.add_comp,Functor.map_add,Preadditive.comp_add]
end

section
variable [Preadditive CentralSpec.Periodic.Cat]
structure Slice (Z : Seq.{0}) (q : ℤ) (n : ℕ) where
  r : ∀ X : BasedSpace.{0}, FiniteBased X → ∀ c : IsCGWH X, reduced ℂ (tower X n) ≃+ PeriodicSpec.Maps Z X c q
  nat : ∀ X Y hx hy cx cy (g : BasedMap X Y) b a, Pull (upMap g n) b a →
    r X hx cx a = L.map (fm cx cy g) ≫ r Y hy cy b

def AtZero (B : Bridge U) (X : BasedSpace.{0}) (cx : IsCGWH X)
    (r : reduced ℂ X ≃+ PeriodicSpec.Maps U.Z X cx 0) : Prop :=
  ∃ e : reduced ℂ X ≃ Spaces.Classes X (target B), Identifies B X e ∧
    ∀ a (g : BasedMap X ((B.Q.obj U.Z).obj.stage 0)),
      e a = post (adjoint ((B.Q.obj U.Z).obj.structureMap 0)) X (cls g) →
      r a ≫ L.map (B.η.app U.Z) = L.map ⟨suspensionSpectrumExtension g⟩

lemma zeroNat (B : Bridge U) (X Y : BasedSpace.{0}) (hx : FiniteBased X) (hy : FiniteBased Y)
    (cx : IsCGWH X) (cy : IsCGWH Y) {r s} (hr : AtZero B X cx r) (hs : AtZero B Y cy s)
    (g : BasedMap X Y) b a (pull : Pull g b a) : r a = L.map (fm cx cy g) ≫ s b := by
  obtain ⟨u,hu,ur⟩ := hr
  obtain ⟨v,hv,vs⟩ := hs
  let p := adjoint ((B.Q.obj U.Z).obj.structureMap 0)
  obtain ⟨z,hz⟩ := (weakPost hy.2.some p (B.omega _ 0)).2 (v b)
  obtain ⟨k,rfl⟩ := Quotient.exists_rep z
  have ha := natural_id B hx hy hu hv g b a pull
  rw [← hz] at ha
  have hi : IsIso (L.map (B.η.app U.Z)) :=
    convenientStableEquivalence.Q_inverts _ (B.stable _)
  apply (cancel_mono (L.map (B.η.app U.Z))).mp
  erw [ur a (k.comp g) ha,Category.assoc,vs b k hz.symm,← L.map_comp]
  apply congrArg L.map
  apply ObjectProperty.hom_ext convenientStages
  apply (suspensionSpectrumStrictAdjunction _ _).injective
  rfl

lemma zeroSlice [stableShiftEquivalence.{0}.functor.Additive]
    (adj : TriangleSpec.adjunction.{0}) (hc : TriangleSpec.freeCofiber.{0}) (B : Bridge U) :
    ∃ z : Slice U.Z 0 0, ∀ X h c, AtZero B X c (z.r X h c) := by
  have ex (X : BasedSpace.{0}) (h : FiniteBased X) (c : IsCGWH X) :
      ∃ r, AtZero B X c r := by
    obtain ⟨u,hu⟩ := identify B h
    obtain ⟨v,hv,ha⟩ := stableAdd adj hc B h c
    have eq (x y) : u (x+y) = sumClass (u x) (u y) := by
      obtain ⟨g,hg⟩ := Quotient.exists_rep (u x)
      obtain ⟨k,hk⟩ := Quotient.exists_rep (u y)
      rw [← hg,← hk]
      exact hu.2 _ _ g k (join g k) hg.symm hk.symm (fun _ => rfl)
    refine ⟨{ toEquiv := u.trans v, map_add' := ?_ },u,hu,?_⟩
    · intro x y
      change v (u (x+y)) = v (u x) + v (u y)
      rw [eq,ha]
    · intro a g e
      change v (u a) ≫ _ = _
      rw [e]
      exact hv g
  choose r hr using ex
  exact ⟨⟨r,fun X Y hx hy cx cy => zeroNat B X Y hx hy cx cy (hr X hx cx) (hr Y hy cy)⟩,hr⟩
end
section
variable [Preadditive CentralSpec.Periodic.Cat]
variable {Z : Seq.{0}} {q : ℤ} {n : ℕ}

def NatStep (d : PeriodicSpec.Step) : Prop :=
  ∀ X Y hx hy (g : BasedMap X Y) b a, Pull (suspMap (suspMap g)) b a →
    Pull g ((d Y hy).symm b) ((d X hx).symm a)

def advanceSlice (d : PeriodicSpec.Step) (hd : NatStep d) (z : Slice Z q n) :
    Slice Z q (n+2) where
  r X hx c := (d _ (fin hx n)).symm.trans (z.r X hx c)
  nat X Y hx hy cx cy g b a h := z.nat X Y hx hy cx cy g _ _ (hd _ _ _ _ (upMap g n) b a h)

abbrev Seed (Z : Seq.{0}) := ∀ (q : ℤ) (j n : ℕ), q + n = 2 * (j : ℤ) → Slice Z q n

/-- Start at the least admissible j (j = 0 or n < 2). Every later
comparison first divides by the same external Bott isomorphism. -/
def build (z : Slice Z 0 0) (seed : Seed Z) (d : PeriodicSpec.Step) (hd : NatStep d)
    (q : ℤ) : ∀ j n : ℕ, q + n = 2 * (j : ℤ) → Slice Z q n
  | 0, 0, h => (show (0 : ℤ) = q by omega) ▸ z
  | j+1, n+2, h => advanceSlice d hd (build z seed d hd q j n (by omega))
  | j, n, h => seed q j n h

lemma assemble (B : Bridge U) (z : Slice U.Z 0 0) (hz : ∀ X h c, AtZero B X c (z.r X h c))
    (seed : Seed U.Z) (d : PeriodicSpec.Step) (hd : NatStep d) :
    ∃ R : Family U.Z, Natural R ∧ Transition R d ∧ Realizes B R := by
  refine ⟨fun q j n e => (build z seed d hd q j n e).r,
    fun q j n e => (build z seed d hd q j n e).nat,?_,?_⟩
  · intro q j n e X hx cx h a
    dsimp only
    rw [build]
    change (build z seed d hd q j n e).r X hx cx ((d _ h).symm (d _ h a)) = _
    rw [AddEquiv.symm_apply_apply]
  · intro X hx cx
    dsimp only
    rw [build]
    exact hz X hx cx

abbrev suspCG {X : BasedSpace.{0}} (cx : IsCGWH X) := suspension_isCGWH X cx
omit [Preadditive CentralSpec.Periodic.Cat] in
theorem tcg {X : BasedSpace.{0}} (cx : IsCGWH X) : ∀ n, IsCGWH (tower X n)
  | 0 => cx
  | n+1 => suspCG (tcg cx n)

variable [stableShiftEquivalence.{0}.functor.Additive]

def SI (hc : TriangleSpec.freeCofiber.{0}) (X : BasedSpace.{0}) (cx : IsCGWH X) : SuspIso X cx :=
  (hc (X := ⟨X,cx⟩) (Y := ⟨X,cx⟩) (.id _)).choose_spec.choose_spec.2.choose

omit [Preadditive CentralSpec.Periodic.Cat] [stableShiftEquivalence.functor.Additive] in
lemma SI_nat (hc : TriangleSpec.freeCofiber.{0}) {X Y : BasedSpace.{0}} (cx : IsCGWH X)
    (cy : IsCGWH Y) (g : BasedMap X Y) :
    (SI hc X cx).hom ≫ S.map (fm cx cy g) =
    fm (suspCG cx) (suspCG cy) (suspMap g) ≫ (SI hc Y cy).hom := by
  have eq (V : BasedSpace.{0}) (c : IsCGWH V) (x) : (SI hc V c).hom.hom.level 0 x = x :=
    (hc (X := ⟨V,c⟩) (Y := ⟨V,c⟩) (.id _)).choose_spec.choose_spec.2.choose_spec.choose_spec.1 x
  apply ObjectProperty.hom_ext convenientStages
  apply (suspensionSpectrumStrictAdjunction _ _).injective
  apply BasedMap.ext
  intro x
  change suspMap g ((SI hc X cx).hom.hom.level 0 x) = (SI hc Y cy).hom.hom.level 0 (suspMap g x)
  erw [eq,eq]

abbrev MH := PeriodicSpec.Maps
def oneShift (hc : TriangleSpec.freeCofiber.{0}) (Z : Seq.{0}) (q : ℤ)
    {X : BasedSpace.{0}} (cx : IsCGWH X) :
    MH Z X cx q ≃+ MH Z (suspension X) (suspCG cx) (q+1) :=
  (cohomologySuspensionAddEquiv _ _ _).trans (changeSource (L.mapIso (SI hc X cx)))

lemma oneNat (hc : TriangleSpec.freeCofiber.{0}) (Z : Seq.{0}) (q : ℤ)
    {X Y : BasedSpace.{0}} (cx : IsCGWH X) (cy : IsCGWH Y) (g : BasedMap X Y) (a : MH Z Y cy q) :
    oneShift hc Z q cx (L.map (fm cx cy g) ≫ a) =
    L.map (fm (suspCG cx) (suspCG cy) (suspMap g)) ≫ oneShift hc Z q cy a := by
  have val {V : BasedSpace.{0}} (c : IsCGWH V) (b : MH Z V c q) :
      oneShift hc Z q c b = L.map (SI hc V c).hom ≫ cohomologySuspensionAddEquiv _ Z q b := by
    exact congrArg (L.map (SI hc V c).hom ≫ ·) (Category.comp_id (cohomologySuspensionAddEquiv _ Z q b))
  rw [val,val]
  erw [cohomologySuspensionAddEquiv_natural (fm cx cy g) Z q a,
    ← Category.assoc,← Category.assoc (L.map (fm _ _ (suspMap g))),← L.map_comp,← L.map_comp,SI_nat]
  rfl

lemma iterNat (hc : TriangleSpec.freeCofiber.{0}) (Z : Seq.{0}) (q : ℤ) (n : ℕ) :
    ∃ e : ∀ X : BasedSpace.{0}, ∀ c : IsCGWH X, MH Z X c q ≃+ MH Z (tower X n) (tcg c n) (q+n),
      ∀ X Y cx cy (g : BasedMap X Y) a, e X cx (L.map (fm cx cy g) ≫ a) =
        L.map (fm (tcg cx n) (tcg cy n) (upMap g n)) ≫ e Y cy a := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    exact ⟨fun _ _ => AddEquiv.refl _,by intros; rfl⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    rw [Nat.cast_succ,← add_assoc]
    refine ⟨fun X c => (e X c).trans (oneShift hc Z (q+n) (tcg c n)),?_⟩
    intro X Y cx cy g a
    erw [AddEquiv.trans_apply,he,AddEquiv.trans_apply]
    exact oneNat hc Z (q+n) (tcg cx n) (tcg cy n) (upMap g n) (e Y cy a)

lemma seedExists (hc : TriangleSpec.freeCofiber.{0}) (hs : TriangleSpec.suspensionEquivalence.{0})
    (P : Period) (b : L.obj Z ≅ P.R.functor.obj (L.obj Z)) (z : Slice Z 0 0) :
    Nonempty (Seed Z) := by
  refine ⟨fun q j n h => Classical.choice ?_⟩
  obtain ⟨e,he⟩ := iterNat hc Z q n
  have h' : Nonempty (L.obj (convenientShift (q+n) Z) ≅ L.obj Z) := by
    rw [h]; exact evenShift Z hs P b j
  let i := h'.some
  let v := fun X c => (e X c).trans (changeTarget i)
  refine ⟨⟨fun X hx cx => (z.r _ (fin hx n) (tcg cx n)).trans (v X cx).symm,?_⟩⟩
  intro X Y hx hy cx cy g y x hxy
  have nat (a : MH Z Y cy q) : v X cx (L.map (fm cx cy g) ≫ a) =
      L.map (fm (tcg cx n) (tcg cy n) (upMap g n)) ≫ v Y cy a := by
    simp only [v,AddEquiv.trans_apply,he,changeTarget,AddEquiv.coe_mk,Iso.homCongr_apply,
      Iso.refl_inv,Category.id_comp,Category.assoc]
  apply (v X cx).injective
  change v X cx ((v X cx).symm (z.r _ (fin hx n) (tcg cx n) x)) =
    v X cx (L.map (fm cx cy g) ≫ (v Y cy).symm (z.r _ (fin hy n) (tcg cy n) y))
  erw [AddEquiv.apply_symm_apply,nat,AddEquiv.apply_symm_apply]
  exact z.nat _ _ (fin hx n) (fin hy n) (tcg cx n) (tcg cy n) (upMap g n) y x hxy
end
section
open Products (pb pb_of pb_comp Model modelStep Cube)
open BottSpec (S2 beta)
open BottProductSpec (wedge)
open GluingSpec (collapse)
open ConnectiveK (sphereTwo sphereTwo_surj sphereTwo_fiber sphereTwo_boundary)
open scoped OnePoint
set_option backward.isDefEq.respectTransparency false

def single (X : BasedSpace.{0}) [CompactSpace X] [T2Space X] : ProductSpec.Pair where
  space := X
  sub := {X.point}
  closed := isClosed_singleton

lemma twoModel (X : BasedSpace.{0}) [CompactSpace X] [T2Space X] :
    Model (Products.cube (single X) 2) (twice X)
      (fun z => suspMk _ (z.1 0) (suspMk X (z.1 1) z.2)) := by
  have m : Model (Products.cube (single X) 0) X Prod.snd := by
    refine ⟨continuous_snd,?_,fun y => Or.inr ⟨(0,y),rfl⟩,?_⟩
    · rintro ⟨v,x⟩ (⟨i,_⟩|h)
      · exact Fin.elim0 i
      exact h
    · intro Y _ f y hf
      refine ⟨⟨fun x => f (0,x),f.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        ?_,hf (0,X.point) (.inr rfl)⟩
      rintro ⟨v,x⟩
      rw [Subsingleton.elim v 0]
      rfl
  exact modelStep _ 1 (modelStep _ 0 m)

abbrev proj2 (X : BasedSpace.{0}) (v : Cube 2 × X) : X × S2 := (v.2,sphereTwo v.1)

/-- Identify the sphere-smash quotient with the double suspension.
Both descriptions are quotients of the same cube, in the indicated order. -/
lemma chartTwo (X : BasedSpace.{0}) [CompactSpace X] [T2Space X] :
    ∃ c : C(X × S2,twice X), Model (wedge X.point) (twice X) c ∧
      ∀ x s u, c (x,square s u) = suspMk _ s (suspMk X u x) := by
  let q := proj2 X
  let p := fun z : Cube 2 × X => suspMk _ (z.1 0) (suspMk X (z.1 1) z.2)
  have hq : Topology.IsQuotientMap q := by
    apply Topology.IsQuotientMap.of_surjective_continuous
    · rintro ⟨x,z⟩
      obtain ⟨v,rfl⟩ := sphereTwo_surj z
      exact ⟨(v,x),rfl⟩
    exact continuous_snd.prodMk (sphereTwo.continuous.comp continuous_fst)
  have mem (v : Cube 2 × X) :
      q v ∈ (wedge X.point).sub ↔ v ∈ (Products.cube (single X) 2).sub := by
    change v.2 = X.point ∨ sphereTwo v.1 = ∞ ↔ Products.face v.1 ∨ v.2 = X.point
    rw [sphereTwo_boundary,or_comm]
    rfl
  have m : Model (Products.cube (single X) 2) (twice X) p := twoModel X
  have eq (v w) (e : q v = q w) : p v = p w := by
    rcases sphereTwo_fiber _ _ (congrArg Prod.snd e) with h|h
    · exact congrArg p (Prod.ext h (congrArg Prod.fst e))
    have hv : q v ∈ (wedge X.point).sub := Or.inr h
    exact (m.base v ((mem v).mp hv)).trans (m.base w ((mem w).mp (e ▸ hv))).symm
  choose r hr using hq.surjective
  have cp (v) : p (r (q v)) = p v := eq _ _ (hr _)
  let c : C(X × S2,twice X) := ⟨p ∘ r,hq.continuous_iff.mpr (m.cont.congr fun v => (cp v).symm)⟩
  refine ⟨c,⟨c.continuous,?_,?_,?_⟩,fun x s u => cp (![s,u],x)⟩
  · intro z hz
    exact m.base _ ((mem _).mp (by rw [hr]; exact hz))
  · intro y
    exact (m.onto y).imp_right fun ⟨v,hv⟩ => ⟨q v,(cp v).trans hv⟩
  · intro Y _ f y hf
    obtain ⟨l,hl,hy⟩ := m.lift ⟨f ∘ q,f.continuous.comp hq.continuous⟩ y
      (fun v hv => hf _ ((mem _).mpr hv))
    exact ⟨l,fun z => (hl (r z)).trans (congrArg f (hr z)),hy⟩

variable {t : Products.Binary.{0}}

def Law (t : Products.Binary.{0}) (X : BasedSpace.{0}) [CompactSpace X] [T2Space X]
    [CompactSpace (twice X)] [T2Space (twice X)]
    (d : reduced ℂ X ≃+ reduced ℂ (twice X)) : Prop :=
  ∃ c : C(X × S2,twice X), (∀ x s u, c (x,square s u) = suspMk _ s (suspMk X u x)) ∧
    Function.Injective (fun a : reduced ℂ (twice X) => pb c a.val) ∧
    ∀ a, pb c (d a).val = t _ (pb ContinuousMap.fst a.val) (pb ContinuousMap.snd beta)

lemma bottLaw (ht : Products.TensorRing t) (X : BasedSpace.{0}) [CompactSpace X] [T2Space X]
    [CompactSpace (twice X)] [T2Space (twice X)] : ∃ d, Law t X d := by
  obtain ⟨c,m,hc⟩ := chartTwo X
  obtain ⟨f,hf,h⟩ := Products.modelEquiv m
  let P := wedge X.point
  let q := collapse P.sub P.closed
  let i := Products.reducedEquiv (A := Products.space P) (B := twice X) f hf
  obtain ⟨inj,b,hb⟩ := (BottProduct.bott t ht).1 X X.point _ _ _
    (pb_of _) (pb_of _) (pb_of q)
  have eq (a : reduced ℂ (twice X)) : pb q (i a).val = pb c a.val := by
    change pb q (pb (⟨f,f.continuous⟩ : C(Products.space P,twice X)) a.val) = _
    rw [pb_comp,show (⟨f,f.continuous⟩ : C(Products.space P,twice X)).comp q = c from ContinuousMap.ext h]
    rfl
  refine ⟨b.trans i.symm,c,hc,?_,?_⟩
  · intro x y e
    exact i.injective (inj ((eq x).trans (e.trans (eq y).symm)))
  · intro x
    rw [← eq,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
    exact hb x

lemma pullEq {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(X,Y)) {p} (h : BundleGroup.Pulls f p) :
    p = pb f := (BundleGroup.pull f).unique h (pb_of f)

lemma lawNat (ht : Products.TensorRing t) {X Y : BasedSpace.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    [CompactSpace (twice X)] [T2Space (twice X)] [CompactSpace (twice Y)] [T2Space (twice Y)]
    {d e} (hd : Law t X d) (he : Law t Y e) (g : BasedMap X Y)
    (b : reduced ℂ (twice Y)) (a : reduced ℂ (twice X)) (h : Pull (suspMap (suspMap g)) b a) :
    Pull g (e.symm b) (d.symm a) := by
  obtain ⟨c,hc,inj,u⟩ := hd
  obtain ⟨k,hk,_,v⟩ := he
  let G := g.hom.prodMap (ContinuousMap.id S2)
  let s : BasedMap (twice X) (twice Y) := suspMap (suspMap g)
  have sq : k.comp G = s.hom.comp c := by
    apply ContinuousMap.ext
    rintro ⟨x,z⟩
    obtain ⟨w,rfl⟩ := sphereTwo_surj z
    change k (g x,square (w 0) (w 1)) = s (c (x,square (w 0) (w 1)))
    rw [hk,hc]
    rfl
  obtain ⟨p,hp,eq⟩ := h
  have ep : pb s.hom b.val = a.val := (pullEq s.hom hp) ▸ eq
  let y := e.symm b
  let x := Products.reducedPull (A := X) (B := Y) g.hom g.point_eq y
  have hx : d x = a := by
    apply inj
    change pb c (d x).val = pb c a.val
    rw [u,← ep,pb_comp,← sq,← pb_comp]
    have by' : pb k b.val = t _ (pb ContinuousMap.fst y.val) (pb ContinuousMap.snd beta) := by
      rw [← v,show e y = b from e.apply_symm_apply _]
    rw [by',(ht.natural G _ (pb_of G)).2,pb_comp,pb_comp]
    change t _ (pb ContinuousMap.fst (pb g.hom y.val)) _ = _
    rw [pb_comp]
    rfl
  exact ⟨pb g.hom,pb_of _,congrArg Subtype.val (d.eq_symm_apply.mpr hx)⟩

lemma normalStep (ht : Products.TensorRing t) :
    ∃ d : PeriodicSpec.Step, PeriodicSpec.Normal t d ∧ NatStep d := by
  let hc (X : BasedSpace.{0}) (h : FiniteBased X) : T2Space X := h.2.some.val.hausdorff
  let f (X : BasedSpace.{0}) (h : FiniteBased X) : FiniteBased (twice X) := fin h 2
  have all (X : BasedSpace.{0}) (h : FiniteBased X) :=
    @bottLaw t ht X h.1 (hc X h) (f X h).1 (hc _ (f X h))
  choose d hd using all
  refine ⟨d,?_,?_⟩
  · intro X h _
    let := h.1
    obtain ⟨c,e,_,v⟩ := hd X h
    refine ⟨c,e,?_⟩
    intro p r w hp hr hw a
    let := (f X h).1
    let := hc _ (f X h)
    rw [pullEq _ hp,pullEq _ hr,pullEq c hw]
    exact v a
  · intro X Y hx hy
    exact @lawNat t ht X Y hx.1 (hc _ hx) hy.1 (hc _ hy) (f X hx).1 (hc _ (f X hx))
      (f Y hy).1 (hc _ (f Y hy)) _ _ (hd X hx) (hd Y hy)
end
section
open PermutationRestriction KTheoryFoundations.Topology
open private loopMap_weakEquivalence from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBarRealizationComparison
open private realizationChart realizationChart_naturality productInverse productInverse_continuous
  productInverse_projection from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false

lemma evaluationWeak (B : Bridge U) (n : ℕ) :
    P202Specs.Topology.IsWeakHomotopyEquivalence (B.h.hom.level n).hom := by
  have e : (B.h.hom.level n).hom =
      (Realize.counitLevel (ConfigurationSpec.level n)).hom.comp ⟨_,(K.e n).symm.continuous⟩ := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨q,y,t,_,h,_⟩ := Realize.cover K.R n ((K.e n).symm x) 0
    have hx : K.e n (realizationChart y t) = x := (K.e n).eq_symm_apply.mp h
    change B.h.hom.level n x = Realize.counitLevel _ ((K.e n).symm x)
    rw [← hx,Homeomorph.symm_apply_apply,B.eval]
    exact (Realize.counit_chart _ _ _).symm
  rw [e]
  exact P202.Topology.weakHomotopyEquivalence_comp _ _
    (P202.Topology.homeomorph_weakHomotopyEquivalence (K.e n).symm)
    (IndexGeometry.TOP05.Cellular.singularCounit.1 (ConfigurationSpec.level n).space).2

lemma evalLoop (B : Bridge U) :
    P202Specs.Topology.IsWeakHomotopyEquivalence (onZero B.h).hom := by
  exact (KTheoryFoundations.Topology.whiteheadCompatibility _).mp
    (loopMap_weakEquivalence (A := TopCat.of (K.Y.obj.stage 1)) (B := TopCat.of (ConfigurationSpec.level 1))
      ⟨(B.h.hom.level 1).hom,(B.h.hom.level 1).point_eq⟩
      ((KTheoryFoundations.Topology.whiteheadCompatibility _).mpr (evaluationWeak B 1)))

lemma display (B : Bridge U) (X : BasedSpace.{0}) (hx : FiniteBased X) (a : reduced ℂ X) :
    ∃ g : BasedMap X (zeroModel K.Y), Displays B a g := by
  obtain ⟨k,hk⟩ := rep hx K a
  obtain ⟨z,hz⟩ := (weakPost hx.2.some _ (evalLoop B)).2 (cls k)
  obtain ⟨g,rfl⟩ := Quotient.exists_rep z
  let := hx.1
  let : T2Space X := hx.2.some.val.hausdorff
  obtain ⟨c,h,_⟩ := vertex hx
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := K.comparison
  obtain ⟨_,_,_,sat,_⟩ := (H X ⟨c,h⟩).2.2
  have eq : ((onZero B.h).comp g).hom.HomotopicRel k.hom {X.point} := Quotient.exact hz
  exact ⟨g,sat _ _ _ hk eq.symm.homotopic⟩

abbrev lev1 (K : Connective) := (K.R.level 1).obj
def simplicialPair (K : Connective) : lev1 K ⊗ lev1 K ⟶ (K.R.level 2).obj where
  app q := TypeCat.ofHom fun z => K.r.pair q 1 1 z.1 z.2
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact (K.r.simpNat f 1 1 z.1 z.2).symm

abbrev E1 (K : Connective) := K.Y.obj.stage 1
def mult (K : Connective) (x y : E1 K) : K.Y.obj.stage 2 :=
  K.e 2 (realization.map (simplicialPair K)
    (productInverse (X := lev1 K) (Y := lev1 K) ((K.e 1).symm x,(K.e 1).symm y)))

lemma mult_chart (q : PermutationSpec.Deg) (x y : (lev1 K).obj q) (u : PermutationSpec.D q) :
    mult K (K.e 1 (realizationChart x u)) (K.e 1 (realizationChart y u)) =
      K.e 2 (realizationChart (K.r.pair q 1 1 x y) u) := by
  have h := productInverse_projection (lev1 K) (lev1 K)
    (realizationChart (X := lev1 K ⊗ lev1 K) (x,y) u)
  change productInverse (realization.map (fst _ _) _,realization.map (snd _ _) _) = _ at h
  erw [realizationChart_naturality,realizationChart_naturality] at h
  unfold mult
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  erw [h,realizationChart_naturality]
  rfl

lemma multCont {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    {x y : V → E1 K} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => mult K (x z) (y z)) := by
  let f : C(V,realization.obj (lev1 K) × realization.obj (lev1 K)) :=
    ⟨_,((K.e 1).symm.continuous.comp hx).prodMk ((K.e 1).symm.continuous.comp hy)⟩
  exact (K.e 2).continuous.comp ((realization.map (simplicialPair K)).hom.continuous.comp
    (productInverse_continuous.comp (continuous_to_kification (K := CompHaus.of V) f)))

lemma multBase (K : Connective) (x : E1 K) :
    mult K (E1 K).point x = (K.Y.obj.stage 2).point ∧ mult K x (E1 K).point = (K.Y.obj.stage 2).point := by
  obtain ⟨q,y,t,_,h,_⟩ := Realize.cover K.R 1 ((K.e 1).symm x) 0
  have hx : K.e 1 (realizationChart y t) = x := (K.e 1).eq_symm_apply.mp h
  have pt (n) : K.e n (realizationChart ((K.R.level n).pt q) t) = (K.Y.obj.stage n).point :=
    (congrArg (K.e n) (Realize.chart_pt _ q t)).trans (K.ept n)
  rw [← hx,← pt 1,mult_chart,mult_chart,K.r.left,K.r.right]
  exact ⟨pt 2,pt 2⟩

lemma multCompare (B : Bridge U) (hl : Geometry U 1) {p} (hp : OnCharts U p) (x y : E1 K) :
    B.h.hom.level 2 (mult K x y) = K.m.pair 1 1 (B.h.hom.level 1 x) (B.h.hom.level 1 y) ∧
    U.j.hom.level 2 (mult K x y) = p 1 1 (U.j.hom.level 1 x) (U.j.hom.level 1 y) := by
  obtain ⟨_,law,ag,_,_,_,loc,_⟩ := hl
  obtain ⟨e,he⟩ := realizationProduct (lev1 K) (lev1 K)
  let z := e.inv ((K.e 1).symm x,(K.e 1).symm y)
  have h := he z
  unfold z at h
  erw [← TopCat.comp_app,e.inv_hom_id] at h
  change ((K.e 1).symm x,(K.e 1).symm y) =
    (realization.map (fst _ _) z,realization.map (snd _ _) z) at h
  obtain ⟨m,⟨a,b⟩,⟨t⟩,hz⟩ := exists_simplexMap_eq _ z
  change realizationChart (X := lev1 K ⊗ lev1 K) (a,b) t = z at hz
  erw [← hz,realizationChart_naturality,realizationChart_naturality] at h
  have hx : K.e 1 (realizationChart a t) = x :=
    (K.e 1).eq_symm_apply.mp (congrArg Prod.fst h).symm
  have hy : K.e 1 (realizationChart b t) = y :=
    (K.e 1).eq_symm_apply.mp (congrArg Prod.snd h).symm
  rw [← hx,← hy,mult_chart,B.eval,B.eval,B.eval,loc,loc,loc,hp,law.locMul]
  exact ⟨ag.2.1 _ _ _ _ _ _,rfl⟩
end
section
open P202.Topology.CellularApproximation.Cylinder
open KuRelativeTensor (edge)
variable {V : Type} [TopologicalSpace V]

def frame (A : Set V) : Set (V × I × I) := {z | z.1 ∈ A ∨ edge z.2.1 z.2.2}

/-- Two successive relative CW cylinders put the axes and all four
edges in a single subcomplex, so weak equivalences reflect this homotopy. -/
lemma reflectFrame [CWStructure V] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (hf : HPi.Spec.weakEquivalence f) (A : Subcomplex V)
    (p q : C(V × I × I,X)) (agree : Set.EqOn p q (frame A.carrier))
    (h : (f.comp p).HomotopicRel (f.comp q) (frame A.carrier)) : p.HomotopicRel q (frame A.carrier) := by
  let := cylinderCWStructure V
  obtain ⟨B,hB⟩ := cylinderCW_relativeSubcomplex V A
  let := cylinderCWStructure (I × V)
  obtain ⟨C,hC⟩ := cylinderCW_relativeSubcomplex (I × V) B
  let g : C(I × I × V,V × I × I) :=
    ⟨fun z => (z.2.2,z.1,z.2.1),continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst)⟩
  let r : C(V × I × I,I × I × V) :=
    ⟨fun z => (z.2.1,z.2.2,z.1),continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst)⟩
  have mem (z) : z ∈ C.carrier ↔ g z ∈ frame A.carrier := by
    rw [hC]
    change z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ B.carrier ↔ _
    rw [hB]
    change z.1 = 0 ∨ z.1 = 1 ∨ z.2.1 = 0 ∨ z.2.1 = 1 ∨ z.2.2 ∈ A.carrier ↔
      z.2.2 ∈ A.carrier ∨ edge z.1 z.2.1
    unfold edge
    tauto
  obtain ⟨H⟩ := h
  have ht : (f.comp (p.comp g)).HomotopicRel (f.comp (q.comp g)) C.carrier :=
    ⟨⟨H.toHomotopy.compContinuousMap g,fun t z hz => H.eq_fst t ((mem z).mp hz)⟩⟩
  obtain ⟨G⟩ := HWeakLift.reflectRel f hf C (f := p.comp g) (g := q.comp g)
    (fun z hz => agree ((mem z).mp hz)) ht
  exact ⟨⟨G.toHomotopy.compContinuousMap r,fun t z hz => G.eq_fst t ((mem (r z)).mpr hz)⟩⟩

lemma evalCont (X : BasedSpace.{0}) :
    Continuous (fun z : loops X × I => asPath z.1 z.2) :=
  (continuous_eval : Continuous (fun z : Path X.point X.point × I => z.1 z.2))

def structureSquare (E : Seq.{0}) (l : C(V,zeroModel E)) : C(V × I × I,E.obj.stage 2) :=
  ⟨fun z => E.obj.structureMap 1 (suspMk _ z.2.1 (asPath (l z.1) z.2.2)),
    (E.obj.structureMap 1).hom.continuous.comp ((continuous_suspMk _).comp
      (continuous_snd.fst.prodMk ((evalCont _).comp
        ((l.continuous.comp continuous_fst).prodMk continuous_snd.snd))))⟩

lemma sqBase (E : Seq.{0}) (l : C(V,zeroModel E)) (A : Set V)
    (hl : ∀ v ∈ A, l v = (zeroModel E).point) (z : V × I × I) (hz : z ∈ frame A) :
    structureSquare E l z = (E.obj.stage 2).point := by
  change E.obj.structureMap 1 (suspMk _ z.2.1 (asPath (l z.1) z.2.2)) = _
  refine Eq.trans (congrArg (E.obj.structureMap 1) (suspMk_eq_point ?_)) (E.obj.structureMap 1).point_eq
  rcases hz with h|h|h|h|h
  · rw [hl _ h]; exact .inr (.inr rfl)
  · exact .inl h
  · exact .inr (.inl h)
  · rw [h,Path.source]; exact .inr (.inr rfl)
  · rw [h,Path.target]; exact .inr (.inr rfl)

lemma liftSquare (B : Bridge U) [CWStructure V] (A : Subcomplex V)
    (l : C(V,D)) (hl : ∀ z ∈ A.carrier, l z = D.point)
    (P : C(V × I × I,K.Y.obj.stage 2))
    (hp : ∀ z ∈ frame A.carrier, P z = (K.Y.obj.stage 2).point)
    (h : ((B.h.hom.level 2).hom.comp P).HomotopicRel
      (structureSquare (spectrum K.a K.v) l) (frame A.carrier)) :
    ∃ k : C(V,zeroModel K.Y), (∀ z ∈ A.carrier, k z = (zeroModel K.Y).point) ∧
      l.Homotopic ((onZero B.h).hom.comp k) ∧
      P.HomotopicRel (structureSquare K.Y k) (frame A.carrier) := by
  obtain ⟨k,hk,H⟩ := HWeakLift.lift (onZero B.h).hom (evalLoop B) V A l
    (ContinuousMap.const _ (zeroModel K.Y).point)
    (fun z => (onZero B.h).point_eq.trans (hl _ z.property).symm)
  have base : ∀ z ∈ A.carrier, k z = (zeroModel K.Y).point := fun z h => hk ⟨z,h⟩
  refine ⟨k,base,H.homotopic,reflectFrame _ (evaluationWeak B 2) A _ _ ?_ (h.trans ?_)⟩
  · intro z hz
    exact (hp z hz).trans (sqBase K.Y k _ base z hz).symm
  · let G := H.some
    let W := spectrum K.a K.v
    let m := structureSquare W G.toHomotopy.toContinuousMap
    refine ⟨⟨⟨⟨fun z => m ((z.1,z.2.1),z.2.2),m.continuous.comp
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)⟩,?_,?_⟩,?_⟩⟩
    · intro z
      exact congrArg (fun x : zeroModel W => W.obj.structureMap 1
        (suspMk _ z.2.1 (asPath x z.2.2))) (G.apply_zero z.1)
    · intro z
      exact (congrArg (fun x : zeroModel W => W.obj.structureMap 1
        (suspMk _ z.2.1 (asPath x z.2.2))) (G.apply_one z.1)).trans
        (B.h.hom.commute 1 z.2.1 (asPath (k z.1) z.2.2)).symm
    · intro t z hz
      exact (sqBase W G.toHomotopy.toContinuousMap (Set.univ ×ˢ A.carrier)
        (fun v hv => (G.eq_fst v.1 hv.2).trans (hl _ hv.2)) ((t,z.1),z.2)
        (Or.imp_left (fun h => ⟨Set.mem_univ _,h⟩) hz)).trans (sqBase W l _ hl z hz).symm
end
section
open KuRelativeTensor (productCW)
set_option backward.isDefEq.respectTransparency false
variable {X Y : BasedSpace.{0}} [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

def crossLoop (g : BasedMap X (zeroModel K.Y)) (k : BasedMap Y (zeroModel K.Y)) :
    C((X × Y) × I × I,K.Y.obj.stage 2) :=
  ⟨fun z => mult K (asPath (g z.1.1) z.2.1) (asPath (k z.1.2) z.2.2),
   multCont ((evalCont _).comp ((g.hom.continuous.comp continuous_fst.fst).prodMk continuous_snd.fst))
     ((evalCont _).comp ((k.hom.continuous.comp continuous_fst.snd).prodMk continuous_snd.snd))⟩

lemma crossBase (g : BasedMap X (zeroModel K.Y)) (k : BasedMap Y (zeroModel K.Y)) :
    ∀ z ∈ frame {w : X × Y | w.1 = X.point ∨ w.2 = Y.point},
      crossLoop g k z = (K.Y.obj.stage 2).point := by
  rintro ⟨⟨x,y⟩,s,u⟩ hz
  change mult K (asPath (g x) s) (asPath (k y) u) = _
  change (x = X.point ∨ y = Y.point) ∨ s = 0 ∨ s = 1 ∨ u = 0 ∨ u = 1 at hz
  rcases hz with (rfl|rfl)|rfl|rfl|rfl|rfl
  · rw [g.point_eq]; exact (multBase K _).1
  · rw [k.point_eq]; exact (multBase K _).2
  · rw [Path.source]; exact (multBase K _).1
  · rw [Path.target]; exact (multBase K _).1
  · rw [Path.source]; exact (multBase K _).2
  · rw [Path.target]; exact (multBase K _).2

/-- Evaluate the product on a common simplex. Lift the tensor
representative relative to the axes and reflect the comparison homotopy
before mapping the entire family into the localization. -/
lemma tensor (B : Bridge U) {cl} (hl : Laurent U cl 1) {t}
    (ext : External K.a K.v K.m.toPairing K.B t) : PeriodicSpec.Tensor B t := by
  obtain ⟨p,hp,_⟩ := hl.2.2.1
  refine ⟨p,hp,display B,?_⟩
  intro X Y hx hy _ _ _ _ r w hr hw a b g k hg hk
  have fx := vertex hx
  have fy := vertex hy
  have cx := ConnectiveK.vertex_finite fx
  have cy := ConnectiveK.vertex_finite fy
  obtain ⟨l,bl,base,P,Q,hP,hQ,H⟩ := (ext X Y cx cy r w hr hw a.val b.val
    ((onZero B.h).comp g).hom ((onZero B.h).comp k).hom hg hk).2
    X.point Y.point fx fy ((onZero B.h).comp g).point_eq ((onZero B.h).comp k).point_eq
  have eqP : P = (B.h.hom.level 2).hom.comp (crossLoop g k) := by
    apply ContinuousMap.ext
    rintro ⟨⟨x,y⟩,s,u⟩
    exact (hP x y s u).trans (multCompare B hl.1 hp (asPath (g x) s) (asPath (k y) u)).1.symm
  have eqQ : Q = structureSquare (spectrum K.a K.v) l :=
    ContinuousMap.ext fun z => hQ z.1 z.2.1 z.2.2
  rw [eqP,eqQ] at H
  obtain ⟨sx,nx,i,hi⟩ := fx
  obtain ⟨sy,ny,j,hj⟩ := fy
  let := productCW X Y
  obtain ⟨A,hA⟩ := KuRelativeTensor.wedge hi hj
  have lift : ∃ m : C(X × Y,zeroModel K.Y), (∀ z ∈ A.carrier, m z = (zeroModel K.Y).point) ∧
      l.Homotopic ((onZero B.h).hom.comp m) ∧
      (crossLoop g k).HomotopicRel (structureSquare K.Y m) (frame A.carrier) := by
    apply liftSquare B A
    · rw [hA]; exact base
    · rw [hA]; exact crossBase g k
    · rw [hA]; exact H
  rw [hA] at lift
  obtain ⟨m,hm,eq,h⟩ := lift
  obtain ⟨_,_,_,_,_,_,_,_,_,C⟩ := K.comparison
  obtain ⟨_,_,_,sat,_⟩ := (C (X × Y) (KuTensor.finite_prod cx cy)).2.2
  exact ⟨m,sat _ _ _ bl eq,hm,_,_,
    fun x y s u => (multCompare B hl.1 hp (asPath (g x) s) (asPath (k y) u)).2,
    fun z s u => U.j.hom.commute 1 s (asPath (m z) u),
    h.comp_continuousMap (U.j.hom.level 2).hom⟩
end

lemma zeroSquare {V W : Seq.{0}} (B : Bridge U) (f : V ⟶ W)
    {X : BasedSpace.{0}} (g : BasedMap X (zeroModel V)) :
    post (onZero (B.Q.map f)) X (post (onZero (B.η.app V)) X (cls g)) =
      post (onZero (B.η.app W)) X (cls ((onZero f).comp g)) := by
  apply congrArg (cls (X := X) (Y := zeroModel (B.Q.obj W)))
  apply BasedMap.ext
  intro x
  apply loop_ext
  intro t
  exact congrArg (fun a : V ⟶ B.Q.obj W => a.hom.level 1 (asPath (g x) t))
    (B.η.naturality f).symm

lemma stages [Preadditive CentralSpec.Periodic.Cat] (B : Bridge U) (R : Family U.Z)
    (hr : Realizes B R) : AtStages B R := by
  intro q j n e X hx cx
  let Y := tower X n
  have hy := fin hx n
  let cy := tcg cx n
  let z := R 0 0 0 rfl Y hy cy
  let u := R q j n e X hx cx
  let s := u.symm.trans z
  have eq (a) : s (u a) = z a := congrArg z (u.symm_apply_apply a)
  refine ⟨cy,s,hy,eq,?_⟩
  intro a g hg
  obtain ⟨v,hv,he⟩ := hr Y hy cy
  let p := adjoint ((B.Q.obj U.Z).obj.structureMap 0)
  obtain ⟨w,hw⟩ := (weakPost hy.2.some p (B.omega _ 0)).2
    (post (onZero (B.η.app U.Z)) Y (cls (PeriodicSpec.image U g)))
  obtain ⟨k,rfl⟩ := Quotient.exists_rep w
  refine ⟨k,hw,(congrArg (· ≫ L.map (B.η.app U.Z)) (eq a)).trans (he a k ?_)⟩
  exact (hv.1 a ((onZero B.h).comp g) hg _ (zeroSquare B B.h g)).trans
    ((zeroSquare B U.j g).trans hw.symm)

theorem compatibility : PeriodicSpec.compatible := by
  obtain ⟨p,add⟩ := Triangles.additive.{0}
  let := p
  let : stableShiftEquivalence.{0}.functor.Additive := add _
  obtain ⟨K,cl,P,y,f,a,U,V,F,G,w,v,can,bott,sign,laur,_,comp,_⟩ := CentralLocalization.result.2
  obtain ⟨B⟩ := bridge laur.2.1
  obtain ⟨t,ht,ext⟩ := K.tensor
  obtain ⟨z,hz⟩ := zeroSlice Triangles.adjunction Triangles.freeCofiber B
  obtain ⟨d,norm,hd⟩ := normalStep ht
  have seed : Nonempty (Seed U.Z) := by
    obtain ⟨_,_,b,_⟩ := comp
    exact seedExists Triangles.freeCofiber Triangles.suspensionEquivalence P b z
  obtain ⟨R,nat,tr,real⟩ := assemble B z hz seed.some d hd
  have r : Regrading U.Z := by
    obtain ⟨_,_,b,_⟩ := comp
    exact regrade U.Z Triangles.suspensionEquivalence Triangles.freeCofiber
      (fun W => cohomologySuspensionAddEquiv W U.Z) P b
  exact ⟨p,K,U,cl,P,y,f,a,F,w,B,t,can,bott,sign,laur,comp,ht,ext,
    (BottProduct.bott t ht).1,⟨R,d,nat,tr,real,stages B R real,norm,tensor B laur ext⟩,
    tower_eq,degrees B,r,groups cohomologySuspensionAddEquiv B r,pairs⟩

end IndexGeometry.TOP05.PeriodicK
