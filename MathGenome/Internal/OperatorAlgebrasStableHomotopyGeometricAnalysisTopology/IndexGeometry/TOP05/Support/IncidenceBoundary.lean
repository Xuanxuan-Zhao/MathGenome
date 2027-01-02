import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IncidenceBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceGenerators
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointTopology.Homotopy.HDiskClass.Spec
open P202.Cellular P202Specs.CellularChains P202Specs.SingularChains P202Specs.RelativeSingularChains
universe u
namespace IndexGeometry.TOP05.IncidenceIntegral
open OrdinarySpec Cohomology IncidenceSpec
open private Rcomp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceGenerators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private lemma exactRel {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hf : Function.Injective f) : (rel f).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  obtain ⟨r,hr⟩ := Ordinary.pushRetract f hf i
  exact (ShortComplex.Splitting.ofExactOfRetraction _
    ((ShortComplex.cokernelSequence_exact _).map (HomologicalComplex.eval _ _ i)) r hr (by
      change Epi ((HomologicalComplex.eval _ _ i).map (cokernel.π (push f)))
      infer_instance)).shortExact

private abbrev liftRed {X : TopCat.{u}} {Y : BasedSpace.{u}} (a : X ⟶ Y.space) :=
  sing.map a ≫ projection sing (basePair Y)

private lemma liftComp {X : TopCat.{u}} {Y Z : BasedSpace.{u}} (a : X ⟶ Y.space)
    (f : BasedMap Y Z) :
    liftRed (Y := Y) a ≫ push f = liftRed (Y := Z) (a ≫ TopCat.ofHom f.hom) := by
  unfold liftRed push
  rw [Category.assoc,projection_map,← Category.assoc,← sing.map_comp]

private lemma comparePair (T : IntegralSuspension.{u}) (P : Pair.{u})
    {A B C D : CW.{u}} (t : Triangle A B C) (k : BasedMap A.val D.val)
    (ht : Function.Injective t.f)
    (l : P.sub ⟶ A.val.space) (r : P.space ⟶ B.val.space)
    (sq : P.inclusion ≫ r = l ≫ TopCat.ofHom t.f.hom)
    (v : P ⟶ basePair C.val) (hv : r ≫ TopCat.ofHom t.g.hom = v.map)
    (n : ℕ) (x : relativeHomology ℤ ℤ P (↑(n+1 : ℕ) : ℤ)) :
    Rmap (n+1) ((suspMap k).comp ((collapse t.f).comp t.cone.toCone))
      (homologyMap (relativeMap sing v) (↑(n+1 : ℕ) : ℤ) x) =
      -T.σ n D (homologyMap (liftRed (Y := D.val) (l ≫ TopCat.ofHom k.hom)) (n : ℤ)
        (pairConnecting ℤ ℤ P n x)) := by
  let a := liftRed (Y := A.val) l
  let b := liftRed (Y := B.val) r
  have w : P202Specs.RelativeSingularChains.inclusion sing P ≫ b = a ≫ push t.f := by
    unfold a b P202Specs.RelativeSingularChains.inclusion
    rw [liftComp,← sq]
    unfold liftRed
    rw [sing.map_comp,Category.assoc]
  let c := cokernel.map _ _ a b w
  let φ : sequence sing P ⟶ rel t.f :=
    ShortComplex.Hom.mk a b c w.symm (cokernel.π_desc _ _ _).symm
  have hzero : push t.f ≫ push t.g = 0 := by
    rw [Ordinary.push_comp]
    have z : t.g.comp t.f = BasedMap.const _ _ := by
      apply BasedMap.ext
      intro y
      change t.cone.fromCone (coneInclusion t.f (t.f y)) = _
      rw [← coneCylinder_zero]
      exact t.kill (0,y)
    rw [z,Ordinary.push_const]
  let q := cokernel.desc (push t.f) (push t.g) hzero
  have hq : (rel t.f).g ≫ q = push t.g := cokernel.π_desc _ _ _
  have cv : c ≫ q = relativeMap sing v := by
    apply (cancel_epi (projection sing P)).mp
    have hc : projection sing P ≫ c = b ≫ (rel t.f).g := cokernel.π_desc _ _ _
    rw [← Category.assoc,hc,Category.assoc,hq,projection_map]
    unfold b
    rw [liftComp,hv]
  have hp := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P
  have h := exactRel _ ht
  have d := HomologySequence.δ_naturality φ (shortExact_of_degreewise_shortExact _ hp) h
    (↑(n+1 : ℕ) : ℤ) (n : ℤ) (by simp)
  have dn : pairConnecting ℤ ℤ P n ≫ homologyMap a (n : ℤ) =
      homologyMap c (↑(n+1 : ℕ) : ℤ) ≫ delta h n := by
    rw [pairConnecting_eq _ _ _ _ hp]
    exact d
  rw [← cv,homologyMap_comp,ModuleCat.comp_apply,← Rcomp]
  erw [T.triangle t h q hq n,
      map_neg,← T.natural n (X := A) (Y := D),← liftComp l k]
  rw [homologyMap_comp a (push k)]
  exact congrArg (fun y => -T.σ n D (Rmap n k y)) (ConcreteCategory.congr_hom dn x).symm

variable {B : FinCW.{u}}

private lemma injPiece {s r : ℤ} (U : Piece (sk B s) ∅) (V : Piece (sk B r) ∅)
    (f : BasedMap U.obj.val V.obj.val)
    (hf : ∀ x, ∃ y, y.val = x.val ∧ f (U.atPt x) = V.atPt y) :
    Function.Injective f := by
  have h : ∀ x, f (U.atPt x) ≠ V.obj.val.point := by
    intro x
    obtain ⟨y,_,hy⟩ := hf x
    rw [hy]
    exact fun e => (V.base y).mp e
  have hz : f (U.q (.inr .unit)) = V.obj.val.point :=
    (congrArg f U.q.point_eq).trans f.point_eq
  intro x y
  obtain ⟨a,rfl⟩ := U.quot.surjective x
  obtain ⟨b,rfl⟩ := U.quot.surjective y
  rcases a with a|⟨⟩ <;> rcases b with b|⟨⟩
  · obtain ⟨c,hc,ec⟩ := hf a
    obtain ⟨d,hd,ed⟩ := hf b
    intro e
    have z := (V.sep c d (ec.symm.trans (e.trans ed))).resolve_right (by simp)
    exact congrArg U.atPt (Subtype.ext (hc.symm.trans ((congrArg Subtype.val z).trans hd)))
  · exact fun e => (h a (e.trans hz)).elim
  · exact fun e => (h b (e.symm.trans hz)).elim
  · exact fun _ => rfl

private def skMap (n : ℕ) (U : Piece (sk B n) ∅) :
    (skeletalPair B.X n).space ⟶ U.obj.val.space :=
  TopCat.ofHom ⟨fun x => U.atPt (intoSk B n x),
    U.q.hom.continuous.comp (continuous_inl.comp (intoSk B n).continuous)⟩

private lemma indexed (D : LayerComparison.{u}) (T : IntegralSuspension.{u})
    (G : Geometry B) (n : ℕ)
    (e : BasedMap (G.L (↑(n+1 : ℕ))).obj.val (suspension (G.L n).obj.val))
    (s r : ℤ) (hs : s = n) (hr : r = ↑(n+1 : ℕ))
    (U : Piece (sk B s) ∅) (V : Piece (sk B r) ∅)
    (t : Triangle U.obj V.obj (G.L r).obj)
    (k : BasedMap U.obj.val (G.L s).obj.val)
    (hf : ∀ x : sk B s, ∃ y : sk B r, y.val = x.val ∧ t.f (U.atPt x) = V.atPt y)
    (hg : ∀ x, t.g (V.atPt x) = (G.L r).atPt x)
    (hk : ∀ x, k (U.atPt x) = (G.L s).atPt x)
    (a : BasedMap (G.L r).obj.val (suspension (G.L s).obj.val))
    (ha : HEq a e)
    (hom : a.hom.HomotopicRel
      ((suspMap k).comp ((collapse t.f).comp t.cone.toCone)).hom {(G.L r).obj.val.point})
    (x : chainGroup B.X ℤ ℤ (n+1)) :
    Rmap (n+1) e (D.layer G (n+1) x) =
      -T.σ n (G.L n).obj (D.layer G n (differential B.X ℤ ℤ n x)) := by
  subst s r
  have he := eq_of_heq ha
  subst a
  let P := skeletalPair B.X (n+1)
  let l := lowerMap B.X (n+1) ≫ skMap n U
  let b := skMap (n+1) V
  have sq : P.inclusion ≫ b = l ≫ TopCat.ofHom t.f.hom := by
    apply TopCat.ext
    intro z
    obtain ⟨y,hy,h⟩ := hf (intoSk B n (lowerMap B.X (n+1) z))
    exact (congrArg V.atPt (Subtype.ext hy.symm)).trans h.symm
  have hv : b ≫ TopCat.ofHom t.g.hom = (layerPair G (n+1)).map := by
    apply TopCat.ext
    exact fun z => hg (intoSk B (n+1) z)
  have hl : l ≫ TopCat.ofHom k.hom = lowerMap B.X (n+1) ≫ (layerPair G n).map := by
    apply TopCat.ext
    exact fun z => hk (intoSk B n (lowerMap B.X (n+1) z))
  have w := comparePair T P (A := U.obj) (B := V.obj) (C := (G.L (↑(n+1 : ℕ))).obj)
    (D := (G.L n).obj) t k (injPiece U V t.f hf) l b sq _ hv n x
  rw [hl] at w
  rw [D.quotient,D.quotient]
  unfold Rmap
  rw [pushHomotopy hom]
  refine w.trans ?_
  unfold liftRed
  rw [sing.map_comp,Category.assoc,← projection_map sing (layerPair G n),
    homologyMap_comp,homologyMap_comp]
  rfl

theorem boundaryFormula : signedBoundary.{u} := by
  intro D T B G n e h x
  let p := -(↑(n+1 : ℕ) : ℤ)
  obtain ⟨a,ha,h'⟩ := h
  exact indexed D T G n e (-(p+1)) (-p) (by dsimp [p]; omega) (by dsimp [p]; omega)
    (G.S (p+1)) (G.S p) (G.ho p) (G.ho (p+1)).g (G.hf p) (G.hg p) (G.hg (p+1)) a ha h' x

private def sphereObject (n : ℕ) : CW.{u} :=
  let C := (sphereCells.{u} n).some
  letI : CWStructure (sphStage.{u} n) := C.val
  ⟨sphStage n,⟨JointTopology.Homotopy.C1_6.cwGenerated _,weakHausdorff_of_t2⟩,⟨C⟩⟩

private lemma intLinear (w : ℤ ≃+ ℤ) (a : ℤ) : w a = a * w 1 := by
  simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using map_zsmul w a (1 : ℤ)

private def stepSign (w : ℤ ≃+ ℤ) : ℤˣ where
  val := -w 1
  inv := -w.symm 1
  val_inv := by rw [neg_mul_neg,← intLinear w.symm,w.symm_apply_apply]
  inv_val := by rw [neg_mul_neg,← intLinear w,w.apply_symm_apply]

private def signs (w : ℕ → ℤ ≃+ ℤ) : ℕ → ℤˣ
  | 0 => 1
  | n+1 => stepSign (w n) * signs w n

private lemma signFormula (w : ℕ → ℤ ≃+ ℤ) (n : ℕ) (a : ℤ) :
    -(w n a) * (signs w n : ℤ) = a * (signs w (n+1) : ℤ) := by
  change _ = a * (-(w n 1) * (signs w n : ℤ))
  rw [intLinear (w n) a,← mul_assoc,mul_neg]

theorem boundaryDegrees : signedDegrees.{u} := by
  obtain ⟨D⟩ := layerComparison.{u}
  obtain ⟨T⟩ := integralSuspension.{u}
  let w := fun n => ((D.gen n).trans (T.σ n (sphereObject n))).trans (D.gen (n+1)).symm
  refine ⟨signs w, ?_⟩
  intro B G n e he i j c a b hc ha hj hk d
  let f := (suspMap b).comp (e.comp c)
  let m := d ((H (n+3)).map (TopCat.ofHom (suspMap (suspMap f)).hom) (d.symm 1))
  let z := Chains.incidenceDegree B.X n i j
  have hm : Rmap (n+1) f (D.gen (n+1) 1) = m • D.gen (n+1) 1 :=
    sphereDegree (n+1) f d _
  have hz : Rmap (n+1) f (D.gen (n+1) 1) =
      -T.σ n (sphereObject n) (D.gen n z) := by
    unfold f
    rw [← Rcomp,← Rcomp,← D.inclusion G (n+1) i c hc,
      boundaryFormula D T G n e he,map_neg]
    erw [
      ← T.natural n (X := (G.L n).obj) (Y := sphereObject n) b,
      D.projection G n a j b ha hj hk]
    rfl
  have h : m = -(w n z) := by
    have h' := congrArg (D.gen (n+1)).symm (hm.symm.trans hz)
    rw [map_zsmul,AddEquiv.symm_apply_apply,zsmul_eq_mul,Int.cast_id,mul_one,map_neg] at h'
    exact h'
  change m * _ = z * _
  rw [h]
  exact signFormula w n z

end IndexGeometry.TOP05.IncidenceIntegral
