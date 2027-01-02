import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HomotopyLES
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs Topology P202Specs.Topology
open JointTopology.Homotopy HRel.Spec C1_2.Spec HReplacements.Spec HCG
open scoped unitInterval
universe u v
namespace IndexGeometry.TOP05
open Spaces HomotopyLES
open private embedding slide proj target genCyl from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder

theorem homotopySequences : HomotopyLES.sequences.{u,v} :=
  ⟨C1_4.pairSequence, C1_8.fibrationLES, cubicalComparison, cubicalComparison,
    fun _ _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩⟩

namespace Cylinder
set_option linter.unusedSectionVars false
variable {X Y : BasedSpace.{u}} (f : Maps X Y)
local notation "M" => cylinder f.hom
local notation "A" => P (bottom f) (origin f)
local notation "i" => cylinderIn f.hom
local notation "r" => cylinderProj f.hom
local notation "j" => cylinderTarget f.hom

private def coord (z : fiber f) : X := (unpack f z).val.1

private def readF (z : fiber f) : Path (f X.point) (f (coord f z)) :=
  (⟨(unpack f z).val.2, (unpack f z).property.1,
    (unpack f z).property.2.trans f.point_eq.symm⟩ : Path (f (coord f z)) (f X.point)).symm

private def writeF (x : X) (p : Path (f X.point) (f x)) : fiber f :=
  (unpack f).symm ⟨(x,p.symm.toContinuousMap),p.symm.source,p.symm.target.trans f.point_eq⟩

private theorem readWrite (x : X) (p : Path (f X.point) (f x)) :
    readF f (writeF f x p) = p := Path.symm_symm p

private theorem writeRead (z : fiber f) : writeF f (coord f z) (readF f z) = z := by
  apply (unpack f).injective
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  exact ContinuousMap.ext fun t => congrArg (unpack f z).val.2 (unitInterval.symm_symm t)

private theorem unpackCont : Continuous (unpack f) :=
  HCGMaps.forgetContinuous (X := rawFiber f)

private theorem coordCont : Continuous (coord f) :=
  (continuous_subtype_val.comp (unpackCont f)).fst

private theorem readFCont : Continuous (fun z : fiber f × I => readF f z.1 z.2) :=
  ((continuous_subtype_val.comp (unpackCont f)).snd.comp continuous_fst).eval
    (unitInterval.continuous_symm.comp continuous_snd)

private theorem writeFCont {D : Type u} [TopologicalSpace D] [CompactlyGeneratedSpace D]
    (a : D → X) (ha : Continuous a) (p : ∀ z, Path (f X.point) (f (a z)))
    (hp : Continuous (fun z : D × I => p z.1 z.2)) :
    Continuous fun z => writeF f (a z) (p z) := by
  change Continuous (fun z => (forgetK (X := rawFiber f)).symm (unpack f (writeF f (a z) (p z))))
  apply (HCGMaps.liftMap _).2
  exact (ha.prodMk (ContinuousMap.continuous_of_continuous_uncurry
    (fun z => (p z).symm.toContinuousMap) (Path.symm_continuous_family p hp))).subtype_mk _

variable [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y]

private def last (p : A) : X :=
  (embedding f.hom).toHomeomorph.symm ((C1_2.evaluation _ (origin f)).map p)

private theorem lastEq (p : A) : i (last f p) = (forgetK p).val 1 :=
  congrArg Subtype.val ((embedding f.hom).toHomeomorph.apply_symm_apply
    ((C1_2.evaluation _ (origin f)).map p))

private theorem lastCont : Continuous (last f) :=
  (embedding f.hom).toHomeomorph.symm.continuous.comp (C1_2.evaluation _ (origin f)).map.continuous

private def readA (p : A) : Path (i X.point) (i (last f p)) :=
  ⟨(forgetK p).val,(forgetK p).property.1,(lastEq f p).symm⟩

private def writeA (x : X) (p : Path (i X.point) (i x)) : A :=
  forgetK.symm ⟨p.toContinuousMap,p.source, x,p.target.symm⟩

private theorem writeACont {D : Type u} [TopologicalSpace D] [CompactlyGeneratedSpace D]
    (a : D → X) (p : ∀ z, Path (i X.point) (i (a z)))
    (hp : Continuous (fun z : D × I => p z.1 z.2)) :
    Continuous fun z => writeA f (a z) (p z) :=
  (HCGMaps.constrained _ _).2 hp

private def forward : C(A,fiber f) :=
  ⟨fun p => writeF f (last f p) ((readA f p).map (proj f.hom)),
    writeFCont f _ (lastCont f) _ ((proj f.hom).comp C1_2.continuous_eval)⟩

private theorem pointed : forward f (base _ _) = center f := by
  apply (unpack f).injective
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact (embedding f.hom).injective (lastEq f (base _ _))
  · exact ContinuousMap.ext fun _ => f.point_eq

section Padding
variable {Z D : Type u} [TopologicalSpace Z] [TopologicalSpace D]
private def pad {a b : Z} (p : Path a b) :=
  ((Path.refl a).trans p).trans (Path.refl b)

private def timing : Path (0 : I) 1 := pad (⟨⟨id, continuous_id⟩,rfl,rfl⟩ : Path (0 : I) 1)

private def vary {a b : Z} (p : Path a b) (s : I) : Path a b where
  toFun t := p (Set.Icc.convexComb (timing t) t s)
  continuous_toFun := p.continuous.comp (Set.Icc.continuous_convexComb_prod.comp
    (timing.continuous.prodMk (continuous_id.prodMk continuous_const)))
  source' := by simp
  target' := by simp

private theorem varyZero {a b : Z} (p : Path a b) : vary p 0 = pad p := by
  ext t
  change p (Set.Icc.convexComb (timing t) t 0) = _
  rw [Set.Icc.convexComb_zero]
  simp only [timing, pad, Path.trans_apply]
  split_ifs <;> simp

private theorem varyOne {a b : Z} (p : Path a b) : vary p 1 = p := by
  ext t
  exact congrArg p (Set.Icc.convexComb_one (timing t) t)

private theorem varyCont {a b : D → Z} (p : ∀ z, Path (a z) (b z))
    (hp : Continuous fun z : D × I => p z.1 z.2) :
    Continuous fun z : (D × I) × I => vary (p z.1.1) z.1.2 z.2 :=
  hp.comp (continuous_fst.fst.prodMk (Set.Icc.continuous_convexComb_prod.comp
    ((timing.continuous.comp continuous_snd).prodMk (continuous_snd.prodMk continuous_fst.snd))))

private theorem hom {g h : C(D,Z)} (F : D × I → Z) (hc : Continuous F)
    (h0 : ∀ z, F (z,0) = g z) (h1 : ∀ z, F (z,1) = h z) : g.Homotopic h :=
  ⟨{ toFun := fun p => F p.swap
     continuous_toFun := hc.comp continuous_swap
     map_zero_left := h0
     map_one_left := h1 }⟩
end Padding

private structure Slide where
  d : C(M,C(I,M))
  start : ∀ z, d z 0 = z
  finish : ∀ z, d z 1 = j (r z)
  fixed : ∀ x t, r (d (i x) t) = f x

private theorem hasSlide : Nonempty (Slide f) := by
  obtain ⟨d,h,k,_,l⟩ := slide f.hom
  refine ⟨⟨d,h,k,fun x t => ?_⟩⟩
  unfold HReplacements.Spec.cylinderIn
  rw [l x 0 t]
  rfl

variable {f} (S : Slide f)
private def leg (z : M) (s : I) : Path z (S.d z s) where
  toFun t := S.d z (t*s)
  continuous_toFun := (S.d z).continuous.comp (continuous_id.mul continuous_const)
  source' := by simp [S.start]
  target' := by simp

private def bend {a b : M} (p : Path a b) (s : I) : Path a b :=
  ((leg S a s).trans (p.map (f := fun z => S.d z s)
    (S.d.continuous.eval continuous_const))).trans (leg S b s).symm

private theorem bendZero {a b : M} (p : Path a b) : bend S p 0 = pad p := by
  ext t
  simp only [bend, pad, Path.trans_apply]
  split_ifs <;> simp [leg, S.start]

private def backPath (x : X) (p : Path (f X.point) (f x)) : Path (i X.point) (i x) :=
  ((leg S (i X.point) 1).trans ((p.map (target f.hom)).cast
    (S.finish (i X.point)) (S.finish (i x)))).trans (leg S (i x) 1).symm

private theorem bendOne (x : X) (p : Path (i X.point) (i x)) :
    bend S p 1 = backPath S x (p.map (proj f.hom)) := by
  unfold bend backPath
  congr 2
  ext t
  exact S.finish (p t)

private theorem projectBack (x : X) (p : Path (f X.point) (f x)) :
    (backPath S x p).map (proj f.hom) = pad p := by
  have aux (t : I) : r (backPath S x p t) = pad p t := by
    simp only [backPath, pad, Path.trans_apply]
    split_ifs
    · exact S.fixed X.point (_ * 1)
    · rfl
    · exact S.fixed x (σ _ * 1)
  ext t
  exact aux t

private theorem tripleCont {D Z : Type u} [TopologicalSpace D] [TopologicalSpace Z]
    {a b c d : D → Z} (p : ∀ z, Path (a z) (b z)) (q : ∀ z, Path (b z) (c z))
    (w : ∀ z, Path (c z) (d z))
    (hp : Continuous fun z : D × I => p z.1 z.2)
    (hq : Continuous fun z : D × I => q z.1 z.2)
    (hw : Continuous fun z : D × I => w z.1 z.2) :
    Continuous fun z : D × I => ((p z.1).trans (q z.1)).trans (w z.1) z.2 :=
  Path.trans_continuous_family (fun z => (p z).trans (q z))
    (Path.trans_continuous_family p hp q hq) w hw

private theorem legCont {D : Type u} [TopologicalSpace D] (a : D → M) (s : D → I)
    (ha : Continuous a) (hs : Continuous s) :
    Continuous (fun z : D × I => leg S (a z.1) (s z.1) z.2) :=
  (S.d.continuous.comp (ha.comp continuous_fst)).eval (continuous_snd.mul (hs.comp continuous_fst))

private theorem bendCont :
    Continuous (fun z : (A × I) × I => bend S (readA f z.1.1) z.1.2 z.2) := by
  refine tripleCont (fun z : A × I => leg S (i X.point) z.2)
    (fun z => (readA f z.1).map (f := fun w => S.d w z.2) (S.d.continuous.eval continuous_const))
    (fun z => (leg S (i (last f z.1)) z.2).symm) ?_ ?_ ?_
  · exact legCont S (fun _ : A × I => i X.point) Prod.snd continuous_const continuous_snd
  · exact (S.d.continuous.comp (C1_2.continuous_eval.comp
      (continuous_fst.fst.prodMk continuous_snd))).eval continuous_fst.snd
  · exact Path.symm_continuous_family (fun z : A × I => leg S (i (last f z.1)) z.2) <|
      legCont S (fun z : A × I => i (last f z.1)) Prod.snd
      ((embedding f.hom).continuous.comp ((lastCont f).comp continuous_fst)) continuous_snd

private def backward : C(fiber f,A) := by
  refine ⟨fun z => writeA f (coord f z) (backPath S _ (readF f z)), ?_⟩
  have : CompactlyGeneratedSpace (fiber f) := generatedK (rawFiber f)
  refine writeACont f (coord f) (fun z => backPath S _ (readF f z)) ?_
  refine tripleCont (fun _ : fiber f => leg S (i X.point) 1)
    (fun z => ((readF f z).map (target f.hom)).cast
      (S.finish (i X.point)) (S.finish (i (coord f z))))
    (fun z => (leg S (i (coord f z)) 1).symm) ?_ ?_ ?_
  · exact legCont S (fun _ : fiber f => i X.point) (fun _ => 1) continuous_const continuous_const
  · exact (target f.hom).comp (readFCont f)
  · exact Path.symm_continuous_family (fun z : fiber f => leg S (i (coord f z)) 1) <|
      legCont S (fun z : fiber f => i (coord f z)) (fun _ => 1)
      ((embedding f.hom).continuous.comp (coordCont f)) continuous_const

private theorem forwardWrite (x : X) (p : Path (i X.point) (i x)) :
    forward f (writeA f x p) = writeF f x (p.map (proj f.hom)) := by
  apply (unpack f).injective
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact (embedding f.hom).injective ((lastEq f (writeA f x p)).trans p.target)
  · rfl

private theorem backForward :
    ((backward S).comp (forward f)).Homotopic (ContinuousMap.id A) := by
  let := HCGMaps.generatedProduct A I
  let mid : C(A,A) := ⟨fun p => writeA f (last f p) (pad (readA f p)), by
    apply writeACont
    unfold pad
    exact tripleCont (fun _ : A => Path.refl (i X.point)) (readA f)
      (fun z => Path.refl (i (last f z))) continuous_const C1_2.continuous_eval
      ((embedding f.hom).continuous.comp ((lastCont f).comp continuous_fst))⟩
  refine ContinuousMap.Homotopic.trans (ContinuousMap.Homotopic.symm (g := (backward S).comp
    (forward f)) (f := mid) ?_) ?_
  · refine hom _ (writeACont f (fun z : A × I => last f z.1)
      (fun z => bend S (readA f z.1) z.2) (bendCont S)) ?_ ?_
    · intro p
      dsimp only
      rw [bendZero]
      rfl
    · intro p
      change writeA f _ (bend S (readA f p) 1) =
        writeA f (last f p) (backPath S _ (readF f (writeF f (last f p)
          ((readA f p).map (proj f.hom)))))
      rw [bendOne]
      exact congrArg (fun q => writeA f (last f p) (backPath S (last f p) q))
        (readWrite f (last f p) ((readA f p).map (proj f.hom))).symm
  · refine hom _ (writeACont f (fun z : A × I => last f z.1)
      (fun z => vary (readA f z.1) z.2) (varyCont (readA f) C1_2.continuous_eval)) ?_ ?_
    · intro p
      dsimp only
      rw [varyZero]
      rfl
    · intro p
      dsimp only
      rw [varyOne]
      rfl

private theorem forwardBack :
    ((forward f).comp (backward S)).Homotopic (ContinuousMap.id (fiber f)) := by
  have : CompactlyGeneratedSpace (fiber f) := generatedK (rawFiber f)
  let := HCGMaps.generatedProduct (fiber f) I
  refine hom _ (writeFCont f (fun z : fiber f × I => coord f z.1)
    ((coordCont f).comp continuous_fst) (fun z => vary (readF f z.1) z.2)
    (varyCont (readF f) (readFCont f))) ?_ ?_
  · intro z
    change writeF f _ (vary (readF f z) 0) =
      forward f (writeA f (coord f z) (backPath S _ (readF f z)))
    rw [forwardWrite, projectBack, varyZero]
  · intro z
    dsimp only
    rw [varyOne, writeRead]
    rfl

private theorem weakPointed {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    {a : U} {b : V} (q : PointedMap U V a b)
    (h : IsWeakHomotopyEquivalence q.map) (n : ℕ) : Function.Bijective (higherInduced n q) := by
  rcases q with ⟨k, rfl⟩
  exact h.2 n a

private theorem projectionInverse :
    HasHomotopyInverse (⟨r, proj f.hom⟩ : C(M,Y)) := by
  obtain ⟨T⟩ := hasSlide f
  refine ⟨⟨j, target f.hom⟩, ContinuousMap.Homotopic.symm ?_, ContinuousMap.Homotopic.refl _⟩
  exact hom (fun w : M × I => T.d w.1 w.2) (T.d.continuous.comp continuous_fst |>.eval
    continuous_snd) T.start T.finish

end Cylinder
open Cylinder

theorem relativeMapComparison : HomotopyLES.comparison.{u} := by
  intro X Y f hX hY
  have : CompactlyGeneratedSpace X := hX.1
  have : CompactlyGeneratedSpace Y := hY.1
  obtain ⟨S⟩ := hasSlide f
  let q : PointedMap (P (bottom f) (origin f)) (fiber f) (base _ _) (center f) :=
    ⟨forward f, pointed f⟩
  have hi : HasHomotopyInverse q.map := ⟨backward S, backForward S, forwardBack S⟩
  have hw := HWeakLaws.ofHomotopyInverse hi
  refine ⟨embedding f.hom, ⟨proj f.hom, projectionInverse⟩, fun _ => rfl,
    q, lastEq f, fun _ _ => rfl, hi, ?_, ?_⟩
  · let e := (C1_2.adjunction 0 (bottom f) (origin f)).trans
      (MulOpposite.opEquiv.symm.trans (HomotopyGroup.pi0EquivZerothHomotopy.trans
        (Equiv.ofBijective _ hw.1)))
    refine ⟨e, ?_, fun a => ⟨C1_2.curry a, fun _ _ => rfl, rfl⟩⟩
    exact congrArg ZerothHomotopy.mk q.point
  · intro n
    obtain ⟨G,hG,_,_,E,_,_,repr,_⟩ := C1_2.groups _ (bottom f) (origin f) n
    let := G
    let L := MulEquiv.ofBijective (higherInduced n q) (weakPointed q hw n)
    refine ⟨G,hG,E.trans L,?_⟩
    intro a
    obtain ⟨b,hb,he⟩ := repr a
    refine ⟨b,hb,?_⟩
    change higherInduced n q (E (cls a)) = _
    rw [he]
    rfl

end IndexGeometry.TOP05
