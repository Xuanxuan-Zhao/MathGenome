import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomFamilies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPages
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreH
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Refine
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomLocalComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomDiskInduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomSuspensionGroups
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Convex.GaugeRescale

noncomputable section
open JointGeometry.Spectra.Specs IndexGeometry.TOP05
open scoped unitInterval
universe u
namespace IndexGeometry.TOP08.ThomFamilies
open ThomFamily
variable {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)}

theorem functorial : ThomFamilySpec.functorial.{u} := by
  constructor
  · intro A X p
    apply BasedMap.ext
    exact Cofiber.coneInd (plusMap p) (fun x => by cases x <;> rfl)
      (fun t a => by cases a <;> rfl)
  · intro A B D X Y Z p q r s t
    apply BasedMap.ext
    exact Cofiber.coneInd (plusMap p) (fun x => by cases x <;> rfl)
      (fun i a => by cases a <;> rfl)

theorem suspensionLaw : ThomFamilySpec.suspensionLaw.{u} :=
  fun p => Cofiber.commute (plusMap p)

private def extendPlus (h : C(I × X,Y)) : C(I × Spaces.plus X,Spaces.plus Y) :=
  ⟨fun z => Sum.map (fun x => h (z.1,x)) id z.2,
    ((continuous_sumElim.2 ⟨continuous_inl.comp h.continuous,
      continuous_inr.comp continuous_snd⟩).comp
      Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,x|x⟩ <;> rfl)⟩

theorem homotopy : ThomFamilySpec.homotopy.{u} := by
  intro A B X Y p q s t L K h
  let b := (coneInclusion (plusMap q)).hom.comp (extendPlus K.toContinuousMap)
  let v : C(I × I × Spaces.plus A,space q) :=
    ⟨fun z => coneCylinder (plusMap q) (z.2.1,extendPlus L.toContinuousMap (z.1,z.2.2)),
      (coneCylinder _).continuous.comp (continuous_snd.fst.prodMk
        ((extendPlus L.toContinuousMap).continuous.comp
          (continuous_fst.prodMk continuous_snd.snd)))⟩
  have h₀ (i : I) (a : Spaces.plus A) : v (i,0,a) = b (i,plusMap p a) := by
    refine (coneCylinder_zero (plusMap q) (extendPlus L.toContinuousMap (i,a))).trans ?_
    apply congrArg (coneInclusion (plusMap q))
    cases a with
    | inl a => exact congrArg Sum.inl (h i a)
    | inr => rfl
  let w := Cofiber.family (plusMap p) b v h₀
    (fun i a => coneCylinder_one (plusMap q) _) (fun i j => coneCylinder_point (plusMap q) j)
  have endpoint (i : I) (r : Square p q) (l : ∀ a, L (i,a) = r.total a)
      (k : ∀ x, K (i,x) = r.base x) : ∀ z, w (i,z) = r.map z := by
    apply Cofiber.coneInd
    · rintro (x | x)
      · exact congrArg (fun y : Y => coneInclusion (plusMap q) (.inl y)) (k x)
      · rfl
    · rintro j (a | a)
      · exact congrArg (fun y : B => coneCylinder (plusMap q) (j,.inl y)) (l a)
      · rfl
  refine ⟨⟨⟨w,endpoint 0 s L.map_zero_left K.map_zero_left,
    endpoint 1 t L.map_one_left K.map_one_left⟩,?_⟩⟩
  rintro i _ (rfl : _ = (space p).point)
  rfl

theorem transport : ThomFamilySpec.transport.{u} := by
  intro A X Y p hp f g K
  let b : C(I × pullTotal p f,X) :=
    ⟨fun z => K (z.1,z.2.val.1), K.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).fst)⟩
  obtain ⟨L,h₀,h⟩ := hp _ b (comparison p f).total
    (fun z => z.property.symm.trans (K.map_zero_left _).symm)
  let s : Square (pull p f) (pull p g) :=
    ⟨⟨fun z => ⟨(z.val.1,L (1,z)),(K.map_one_left _).symm.trans (h 1 z).symm⟩,
      ((continuous_subtype_val.fst).prodMk
        (L.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
      .id _,fun _ => rfl⟩
  refine ⟨s,L,rfl,h₀,h,fun _ => rfl,?_⟩
  have ht := homotopy (comparison p f) ((comparison p g).comp s)
    ⟨L,h₀,fun _ => rfl⟩ K h
  rw [functorial.2] at ht
  exact ht.symm

open CofiberSpec (cls)

private theorem twoSplittings {U V : BasedSpace.{u}} (c : BasedMap U V)
    (d : BasedMap V U) (r : BasedMap U V)
    (hd : cls (c.comp d) = cls (.id _)) (hr : cls (d.comp r) = cls (.id _)) :
    ThomFamily.Equivalence c := by
  have hc : cls c = cls r := calc
    cls c = cls (c.comp (d.comp r)) :=
      Quotient.sound (((Cofiber.hom hr).comp_continuousMap c.hom).symm)
    _ = cls r := congrArg (CofiberSpec.pull r _) hd
  refine ⟨d,?_,Cofiber.hom hd⟩
  exact ((Cofiber.hom hc).comp_continuousMap d.hom).trans (Cofiber.hom hr)

/- Compare a lift covering g to an arbitrary square over g ∘ b. Lifting
from all starting times lets us use a backwards lift without assuming that
constant paths are lifted to constant paths. -/
set_option maxHeartbeats 1200000 in
private theorem liftInverse (p : C(A,X)) (hp : Fibration p)
    (f : C(Y,X)) (g : C(X,Y)) (K : (ContinuousMap.id X).Homotopy (f.comp g)) :
    ∃ d : Square p (pull p f),
      cls ((comparison p f).map.comp d.map) = cls (.id _) ∧
      ∀ (b : C(Y,X)) (m : Square (pull p f) (pull p f)), m.base = g.comp b →
      ∃ r : Square (pull p f) p, cls (d.map.comp r.map) = cls m.map := by
  let Z := TopCat.of {z : I × X × A // p z.2.2 = K (z.1,z.2.1)}
  let H : C(I × Z,X) :=
    ⟨fun z => K (max z.1 z.2.val.1,z.2.val.2.1),
      K.continuous.comp ((continuous_fst.max (continuous_subtype_val.comp continuous_snd).fst).prodMk
        (continuous_subtype_val.comp continuous_snd).snd.fst)⟩
  obtain ⟨L,h₀,hL⟩ := hp Z H ⟨fun z => z.val.2.2,continuous_subtype_val.snd.snd⟩
    (by intro z; change _ = K (max (0 : I) z.val.1,_); rw [max_eq_right (unitInterval.nonneg')]; exact z.property)
  have last (z : Z) : p (L (1,z)) = f (g z.val.2.1) := by
    rw [hL]
    change K (max (1 : I) z.val.1,_) = _
    rw [max_eq_left (unitInterval.le_one')]
    exact K.map_one_left _
  let j : C(A,Z) := ⟨fun a => ⟨(0,p a,a),(K.map_zero_left _).symm⟩,
    (continuous_const.prodMk (p.continuous.prodMk continuous_id)).subtype_mk _⟩
  let d : Square p (pull p f) :=
    ⟨⟨fun a => ⟨(g (p a),L (1,j a)),(last (j a)).symm⟩,
      ((g.continuous.comp p.continuous).prodMk
        (L.continuous.comp (continuous_const.prodMk j.continuous))).subtype_mk _⟩,g,fun _ => rfl⟩
  refine ⟨d,?_,?_⟩
  · let J : (identity p).total.Homotopy ((comparison p f).comp d).total :=
      ⟨⟨fun z => L (z.1,j z.2),L.continuous.comp
        (continuous_fst.prodMk (j.continuous.comp continuous_snd))⟩,
        fun a => h₀ (j a),fun _ => rfl⟩
    have w := homotopy (identity p) ((comparison p f).comp d) J K (by
      intro i a
      refine (hL i (j a)).trans ?_
      change K (max i 0,p a) = _
      rw [max_eq_left (unitInterval.nonneg')]; rfl)
    rw [functorial.1, functorial.2] at w
    exact Quotient.sound w.symm
  intro b m hm
  let W := pullTotal p f
  let x := b.comp (pull p f)
  let a := (comparison p f).total.comp m.total
  have ha (z : W) : p (a z) = f (g (x z)) := by
    refine ((m.total z).property.symm).trans (congrArg f ?_)
    exact (m.comm z).trans (congrArg (fun l : C(Y,Y) => l (pull p f z)) hm)
  let U : C(I × W,X) := ⟨fun z => K (unitInterval.symm z.1,x z.2),
    K.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (x.continuous.comp continuous_snd))⟩
  obtain ⟨V,hV₀,hV⟩ := hp W U a (by
    intro z
    change _ = K (unitInterval.symm 0,x z)
    rw [unitInterval.symm_zero]
    exact (ha z).trans (K.map_one_left _).symm)
  let v : C(I × W,A) := ⟨fun z => V (unitInterval.symm z.1,z.2),
    V.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
  have hv (i : I) (z : W) : p (v (i,z)) = K (i,x z) := by
    refine (hV _ z).trans ?_
    change K (unitInterval.symm (unitInterval.symm i),x z) = _
    rw [unitInterval.symm_symm]
  let r : Square (pull p f) p :=
    ⟨⟨fun z => v (0,z),v.continuous.comp (continuous_const.prodMk continuous_id)⟩,b,
      fun z => (hv 0 z).trans (K.map_zero_left _)⟩
  let w : C(I × W,Z) := ⟨fun z => ⟨(z.1,x z.2,v z),hv _ _⟩,
    (continuous_fst.prodMk ((x.continuous.comp continuous_snd).prodMk v.continuous)).subtype_mk _⟩
  let l : C(I × W,W) :=
    ⟨fun z => ⟨(g (x z.2),L (1,w z)),(last (w z)).symm⟩,
      (((g.continuous.comp x.continuous).comp continuous_snd).prodMk
        (L.continuous.comp (continuous_const.prodMk w.continuous))).subtype_mk _⟩
  have ht (i : I) (z : W) : p (L (i,w (1,z))) = f (g (x z)) := by
    rw [hL]
    change K (max i 1,x z) = _
    rw [max_eq_right (unitInterval.le_one')]
    exact K.map_one_left _
  let n : Square (pull p f) (pull p f) :=
    ⟨⟨fun z => l (1,z),l.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      g.comp b,fun _ => rfl⟩
  let l' : C(I × W,W) :=
    ⟨fun z => ⟨(g (x z.2),L (z.1,w (1,z.2))),(ht z.1 z.2).symm⟩,
      (((g.continuous.comp x.continuous).comp continuous_snd).prodMk
        (L.continuous.comp (continuous_fst.prodMk
          (w.continuous.comp (continuous_const.prodMk continuous_snd))))).subtype_mk _⟩
  have hl (z : W) : l' (0,z) = m.total z := by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (fun u : C(Y,Y) => u (pull p f z)) hm.symm).trans (m.comm z).symm
    · refine (h₀ (w (1,z))).trans ?_
      change V (unitInterval.symm 1,z) = _
      rw [unitInterval.symm_one]
      exact hV₀ z
  have e₁ := homotopy (d.comp r) n ⟨l,by
      intro z
      have he : w (0,z) = j (r.total z) := Subtype.ext (Prod.ext rfl (Prod.ext (r.comm z).symm rfl))
      exact Subtype.ext (Prod.ext (congrArg g (r.comm z).symm) (congrArg (fun u => L (1,u)) he)),fun _ => rfl⟩
    (.refl _) (fun _ _ => rfl)
  have e₂ := homotopy m n ⟨l',hl,fun _ => rfl⟩
    ((ContinuousMap.Homotopy.refl (g.comp b)).cast hm.symm rfl) (fun _ _ => rfl)
  rw [functorial.2] at e₁
  exact ⟨r,Quotient.sound (e₁.trans e₂.symm)⟩

theorem baseChange : ThomFamilySpec.baseChange.{u} := by
  intro A X Y p hp e
  obtain ⟨K⟩ := e.right_inv.symm
  obtain ⟨J⟩ := e.left_inv.symm
  obtain ⟨d,hd,fac⟩ := liftInverse p hp e.toFun e.invFun K
  let f := e.toFun
  let b := e.invFun.comp f
  let U : C(I × pullTotal p f,X) :=
    ⟨fun z => f (J (z.1,z.2.val.1)), f.continuous.comp (J.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).fst))⟩
  obtain ⟨V,h₀,h⟩ := hp _ U (comparison p f).total
    (fun z => z.property.symm.trans (congrArg f (J.map_zero_left _).symm))
  let W := pullTotal p f
  let l : C(I × W,W) :=
    ⟨fun z => ⟨(J (z.1,z.2.val.1),V z),(h _ _).symm⟩,
      ((J.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd).fst)).prodMk V.continuous).subtype_mk _⟩
  let m : Square (pull p f) (pull p f) :=
    ⟨⟨fun z => l (1,z),l.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      b, fun z => J.map_one_left z.val.1⟩
  have h₁ := homotopy (identity (pull p f)) m
    ⟨l,fun z => Subtype.ext (Prod.ext (J.map_zero_left _) (h₀ z)),fun _ => rfl⟩
    J (fun _ _ => rfl)
  rw [functorial.1] at h₁
  obtain ⟨r,hr⟩ := fac f m rfl
  exact twoSplittings _ _ r.map hd (hr.trans (Quotient.sound h₁.symm))

namespace Radial
open JointTopology JointTopology.Bundles JointTopology.Bundles.Frames Set Topology

lemma compactBase (X : TopCat.{u}) (h : FiniteCW X) : CompactSpace X := by
  obtain ⟨c,hc⟩ := h
  let D := Σ n, P202.Cellular.Cell X n
  have hD (d : D) : IsCompact (P202.Cellular.closedCell X d.1 d.2) :=
    isCompact_range (P202.Cellular.characteristic X d.1 d.2).continuous
  apply isCompact_univ_iff.mp
  apply (isCompact_iUnion hD).of_isClosed_subset isClosed_univ
  rw [← c.cover]
  intro x hx
  obtain ⟨n,hx⟩ := mem_iUnion.mp hx
  obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨n,i⟩,P202.Cellular.interiorInclusion n z,rfl⟩

variable {D : Type u} [TopologicalSpace D] [T2Space D] [CompactSpace D]
lemma partFacts (V : VBundle ℝ D) (g : V.Metric) :
    Continuous (fun p : V.Total => g.inner p.1 p.2 p.2) ∧
    Continuous (fun z : V.Total × ℝ => (⟨z.1.1,z.2 • z.1.2⟩ : V.Total)) ∧
    IsCompact {p : V.Total | g.inner p.1 p.2 p.2 = 1} := by
  obtain ⟨N,i,r,ci,cr,hi,_,_,hg⟩ := Ambient.fixed V (some g)
  have cp := FiberBundle.continuous_proj V.F V.E
  have eq (x v) : g.inner x v v = ∑ j, (i x v j)^2 := by
    rw [← hg g rfl]
    simp [pairing,pow_two]
  have cn : Continuous (fun p : V.Total => g.inner p.1 p.2 p.2) := by
    simp_rw [eq]
    exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp ci).pow 2
  refine ⟨cn,?_,?_⟩
  · refine (cr.comp ((cp.comp continuous_fst).prodMk
      (continuous_snd.smul (ci.comp continuous_fst)))).congr ?_
    rintro ⟨⟨x,v⟩,t⟩
    change (⟨x,r x (t • i x v)⟩ : V.Total) = ⟨x,t • v⟩
    rw [map_smul,hi]
  · let box : Set (Std ℝ N) := Icc (fun _ => -1) (fun _ => 1)
    apply ((isCompact_univ.prod (show IsCompact box from isCompact_Icc)).image cr).of_isClosed_subset
      (isClosed_eq cn continuous_const)
    rintro ⟨x,v⟩ (h : g.inner x v v = 1)
    rw [eq] at h
    have b (j : Fin N) : (i x v j)^2 ≤ 1 :=
      (Finset.single_le_sum (f := fun k => (i x v k)^2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)).trans h.le
    exact ⟨(x,i x v),⟨mem_univ _,(fun j => by dsimp; nlinarith [b j]),
      (fun j => by dsimp; nlinarith [b j])⟩,by simp [hi]⟩

variable (V : PlaneBundle ℝ X) (g : V.Metric)
def scale (t : ℝ) (a : V.Total) : V.Total := ⟨a.1,⟨a.2.1,t • a.2.2⟩⟩

lemma scaleEq (t : ℝ) (a : V.Total) :
    scale V t a = V.point (V.proj a) (t • V.vector a) := by
  obtain ⟨n,⟨⟨x,h⟩,v⟩⟩ := a
  subst n
  rfl

lemma normScale (t : ℝ) (a : V.Total) :
    Thom.normSq V g (scale V t a) = t^2 * Thom.normSq V g a := by
  let m := g a.1
  change m.inner a.2.1 (t • a.2.2) (t • a.2.2) = t^2 * m.inner a.2.1 a.2.2 a.2.2
  rw [m.smul,← m.symm _ a.2.2 (t • a.2.2),m.smul,star_trivial,pow_two,mul_assoc]

variable [T2Space X] [CompactSpace X]

omit [T2Space X] in
lemma levelCompact (n : ℕ) : CompactSpace (Level V.rank n) :=
  isCompact_iff_compactSpace.mp (isClosed_eq V.rank.continuous continuous_const).isCompact

include g in
lemma scaleCont : Continuous (fun z : V.Total × ℝ => scale V z.2 z.1) := by
  have := levelCompact V
  have h : Continuous (fun z : Σ n, (V.part n).Total × ℝ =>
      scale V z.2.2 ⟨z.1,z.2.1⟩) := by
    apply continuous_sigma_iff.mpr
    intro n
    exact continuous_sigmaMk.comp (partFacts (V.part n) (g n)).2.1
  exact h.comp Homeomorph.sigmaProdDistrib.continuous

lemma sphereCompact : CompactSpace (Thom.Sphere V g) := by
  have := levelCompact V
  have hf := (isCompact_range V.rank.continuous).finite DiscreteTopology.isDiscrete
  let S (n : ℕ) := {p : (V.part n).Total | (g n).inner p.1 p.2 p.2 = 1}
  have hc : IsCompact {a : V.Total | Thom.normSq V g a = 1} := by
    have e : {a : V.Total | Thom.normSq V g a = 1} =
        ⋃ n ∈ range V.rank, Sigma.mk n '' S n := by
      ext a
      constructor
      · intro ha
        exact mem_iUnion₂.mpr ⟨a.1,⟨a.2.1.val,a.2.1.property⟩,a.2,ha,rfl⟩
      · intro ha
        obtain ⟨n,_,a,hmem,rfl⟩ := mem_iUnion₂.mp ha
        exact hmem
    rw [e]
    exact hf.isCompact_biUnion fun n _ =>
      (partFacts (V.part n) (g n)).2.2.image continuous_sigmaMk
  apply isCompact_iff_compactSpace.mp
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  apply hc.of_isClosed_subset
  · have cn : Continuous (Thom.normSq V g) :=
      continuous_sigma_iff.mpr fun n => (partFacts (V.part n) (g n)).1
    convert isClosed_eq cn (continuous_const (y := (1 : ℝ))) using 1
    ext a
    exact ⟨fun ⟨b,hb,e⟩ => e ▸ (show Thom.normSq V g b.val = 1 from hb),
      fun h => ⟨⟨a,le_of_eq h⟩,h,rfl⟩⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact hb

lemma partHausdorff (V : VBundle ℝ D) : T2Space V.Total := by
  obtain ⟨N,i,r,ci,cr,hi,_⟩ := Ambient.fixed V none
  have cp := FiberBundle.continuous_proj V.F V.E
  exact (Function.LeftInverse.isEmbedding (by rintro ⟨x,v⟩; simp [hi]) cr (cp.prodMk ci)).t2Space

omit [T2Space X] [CompactSpace X] in
lemma zeroNorm (x : X) : Thom.normSq V g (V.point x 0) = 0 := by
  have h := normScale V g 0 (V.point x 0)
  rw [scaleEq,zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  exact h

def zeroDisk (x : X) : Thom.Disk V g :=
  ⟨V.point x 0,(zeroNorm V g x).le.trans zero_le_one⟩

lemma zeroCont : Continuous (zeroDisk V g) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro x
  have ho : IsOpen {y | V.rank y = V.rank x} :=
    (isOpen_discrete ({V.rank x} : Set ℕ)).preimage V.rank.continuous
  apply ContinuousOn.continuousAt _ (ho.mem_nhds (show V.rank x = V.rank x from rfl))
  rw [continuousOn_iff_continuous_domRestrict]
  suffices hh : ∀ n, Continuous (fun y : Level V.rank n => V.point y.val 0) from hh _
  intro n
  let W := V.part n
  have := levelCompact V n
  obtain ⟨N,i,r,ci,cr,_⟩ := Ambient.fixed W none
  refine (continuous_sigmaMk (i := n) |>.comp
    (cr.comp (continuous_id.prodMk (continuous_const (y := (0 : Std ℝ N)))))).congr ?_
  rintro ⟨y,h⟩
  change (⟨n,⟨⟨y,h⟩, r _ 0⟩⟩ : V.Total) = V.point y 0
  rw [map_zero]
  subst n
  rfl

def ray (t : I) (a : Thom.Sphere V g) : Thom.Disk V g :=
  ⟨scale V t a.val.val,by
    rw [normScale,show Thom.normSq V g a.val.val = 1 from a.property,mul_one]
    exact pow_le_one₀ t.property.1 t.property.2⟩

omit [T2Space X] [CompactSpace X] in
lemma rayNorm (t : I) (a : Thom.Sphere V g) :
    Thom.normSq V g (ray V g t a).val = (t : ℝ)^2 := by
  change Thom.normSq V g (scale V _ _) = _
  rw [normScale,show Thom.normSq V g a.val.val = 1 from a.property,mul_one]

omit [T2Space X] [CompactSpace X] in
lemma rayZero (a : Thom.Sphere V g) : ray V g 0 a = zeroDisk V g (projection V g a) := by
  apply Subtype.ext
  change scale V 0 _ = _
  rw [scaleEq,zero_smul]
  rfl

omit [T2Space X] [CompactSpace X] in
lemma rayOne (a : Thom.Sphere V g) : ray V g 1 a = a.val := by
  apply Subtype.ext
  change scale V 1 a.val.val = a.val.val
  simp [scale]

lemma rayCont : Continuous (fun z : I × Thom.Sphere V g => ray V g z.1 z.2) :=
  ((scaleCont V g).comp ((continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_snd)).prodMk
    (continuous_subtype_val.comp continuous_fst))).subtype_mk _

abbrev Raw := X ⊕ (I × Thom.Sphere V g)

def radial : C(Raw V g,Thom.Disk V g) :=
  ⟨Sum.elim (zeroDisk V g) (fun z => ray V g z.1 z.2),
    continuous_sumElim.mpr ⟨zeroCont V g,rayCont V g⟩⟩

omit [T2Space X] [CompactSpace X] in
lemma scaleScale (t s : ℝ) (a : V.Total) :
    scale V t (scale V s a) = scale V (t*s) a := by simp [scale,mul_smul]; rfl

lemma radialSurj : Function.Surjective (radial V g) := by
  rintro ⟨a,ha⟩
  by_cases h : a.2.2 = 0
  · refine ⟨.inl (V.proj a),Subtype.ext ?_⟩
    change V.point (V.proj a) 0 = a
    obtain ⟨n,⟨⟨x,hx⟩,v⟩⟩ := a
    subst n
    change v = 0 at h
    subst v
    rfl
  have hp : 0 < Thom.normSq V g a := (g a.1).pos _ _ h
  let t := Real.sqrt (Thom.normSq V g a)
  have ht : t^2 = Thom.normSq V g a := Real.sq_sqrt hp.le
  have ht' : 0 < t := Real.sqrt_pos.2 hp
  have hu : Thom.normSq V g (scale V t⁻¹ a) = 1 := by
    rw [normScale,inv_pow,ht,inv_mul_cancel₀ hp.ne']
  refine ⟨.inr (⟨t,ht'.le,by nlinarith⟩,⟨⟨_,hu.le⟩,hu⟩),Subtype.ext ?_⟩
  change scale V t (scale V t⁻¹ a) = a
  rw [scaleScale,mul_inv_cancel₀ ht'.ne']
  simp [scale]

lemma radialQuotient : IsQuotientMap (radial V g) := by
  have := levelCompact V
  have : ∀ n, T2Space (V.part n).Total := fun n => partHausdorff _
  have := sphereCompact V g
  exact IsQuotientMap.of_surjective_continuous (radialSurj V g) (radial V g).continuous

abbrev P := plusMap (projection V g)
def rawCone : C(Raw V g,space (projection V g)) :=
  ⟨Sum.elim (fun x => coneInclusion (P V g) (.inl x))
    (fun z => coneCylinder (P V g) (z.1,.inl z.2)),
    continuous_sumElim.mpr ⟨(coneInclusion _).hom.continuous.comp continuous_inl,
      (coneCylinder _).continuous.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩⟩

omit [T2Space X] [CompactSpace X] in
lemma zeroRay (x : X) (t : I) (a : Thom.Sphere V g)
    (e : zeroDisk V g x = ray V g t a) :
    coneInclusion (P V g) (.inl x) = coneCylinder (P V g) (t,.inl a) := by
  have h := congrArg (fun d : Thom.Disk V g => Thom.normSq V g d.val) e
  change Thom.normSq V g (V.point x 0) = Thom.normSq V g (ray V g t a).val at h
  rw [zeroNorm,rayNorm] at h
  have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by nlinarith)
  subst t
  rw [rayZero] at e
  have he : x = projection V g a := congrArg (fun d : Thom.Disk V g => V.proj d.val) e
  subst x
  exact (coneCylinder_zero (P V g) (.inl a)).symm

lemma factor : Function.FactorsThrough (rawCone V g) (radial V g) := by
  rintro (x|⟨s,a⟩) (y|⟨t,b⟩) e
  · have he : x = y := congrArg (fun d : Thom.Disk V g => V.proj d.val) e
    rw [he]
  · exact zeroRay V g x t b e
  · exact (zeroRay V g y s a e.symm).symm
  · change ray V g s a = ray V g t b at e
    have h := (rayNorm V g s a).symm.trans
      ((congrArg (fun d : Thom.Disk V g => Thom.normSq V g d.val) e).trans (rayNorm V g t b))
    have ht : s = t := Subtype.ext (show (s : ℝ) = t by nlinarith [s.property.1,t.property.1])
    subst t
    by_cases h₀ : s = 0
    · subst s
      exact (zeroRay V g _ _ a (rayZero V g a).symm).symm.trans
        (zeroRay V g _ _ b ((rayZero V g a).symm.trans e))
    have hn : (s : ℝ) ≠ 0 := fun he => h₀ (Subtype.ext he)
    have he : scale V s a.val.val = scale V s b.val.val := congrArg Subtype.val e
    have hh := congrArg (scale V (s : ℝ)⁻¹) he
    rw [scaleScale,scaleScale,inv_mul_cancel₀ hn] at hh
    have one (z : V.Total) : scale V 1 z = z := by simp [scale]
    rw [one,one] at hh
    have : a = b := Subtype.ext (Subtype.ext hh)
    rw [this]

def fromDisk : C(Thom.Disk V g,space (projection V g)) :=
  (radialQuotient V g).lift (rawCone V g) (factor V g)

lemma fromRadial (z : Raw V g) : fromDisk V g (radial V g z) = rawCone V g z :=
  DFunLike.congr_fun ((radialQuotient V g).lift_comp (rawCone V g) (factor V g)) z

lemma fromBoundary (d : Thom.Disk V g) (hd : d ∈ Thom.boundary V g) :
    fromDisk V g d = (space (projection V g)).point := by
  let a : Thom.Sphere V g := ⟨d,hd⟩
  exact (congrArg (fromDisk V g) (rayOne V g a)).symm.trans
    ((fromRadial V g (.inr (1,a))).trans (coneCylinder_one (P V g) (.inl a)))

def back : BasedMap (Thom.space V g) (space (projection V g)) := by
  let w := Sum.elim (fromDisk V g) (fun _ : PUnit.{u+1} => (space (projection V g)).point)
  have hw (a : Thom.Augmented V g) (h : Thom.atInfinity V g a) :
      w a = (space (projection V g)).point := by
    cases a with
    | inl d => exact fromBoundary V g d h
    | inr => rfl
  exact ⟨⟨Quot.lift w (fun a b e => (hw a e.1).trans (hw b e.2).symm),
    continuous_quot_lift _ (continuous_sumElim.mpr
      ⟨(fromDisk V g).continuous,continuous_const⟩)⟩,rfl⟩

def forth : BasedMap (space (projection V g)) (Thom.space V g) := by
  let b : BasedMap (Spaces.plus X) (Thom.space V g) :=
    ⟨⟨Sum.elim (fun x => Thom.mk V g (zeroDisk V g x)) (fun _ => (Thom.space V g).point),
      continuous_sumElim.mpr ⟨(Thom.mk V g).continuous.comp (zeroCont V g),continuous_const⟩⟩,rfl⟩
  let v : C(I × Spaces.plus (TopCat.of (Thom.Sphere V g)),Thom.space V g) :=
    ⟨fun z => z.2.elim (fun a => Thom.mk V g (ray V g z.1 a))
        (fun _ => (Thom.space V g).point),
      ((continuous_sumElim.2 ⟨(Thom.mk V g).continuous.comp (rayCont V g),
        continuous_const⟩).comp Homeomorph.prodSumDistrib.continuous).congr
          (by rintro ⟨t,x|x⟩ <;> rfl)⟩
  refine Cofiber.glue (P V g) b v ?_ ?_ (fun _ => rfl)
  · rintro (a|a)
    · exact congrArg (Thom.mk V g) (rayZero V g a)
    · rfl
  · rintro (a|a)
    · refine (congrArg (Thom.mk V g) (rayOne V g a)).trans ?_
      exact Quot.sound (r := collapseRel (Thom.atInfinity V g))
        (a := Sum.inl a.val) (b := Sum.inr PUnit.unit) ⟨a.property,trivial⟩
    · rfl

lemma backForth : Function.LeftInverse (back V g) (forth V g) := by
  intro z
  induction z using Cofiber.coneInd (P V g) with
  | l x =>
    cases x with
    | inl x => exact fromRadial V g (.inl x)
    | inr x => rfl
  | r t a =>
    cases a with
    | inl a => exact fromRadial V g (.inr (t,a))
    | inr a => exact (coneCylinder_point (P V g) t).symm

lemma forthBack : Function.RightInverse (back V g) (forth V g) := by
  intro z
  induction z using Quot.ind with
  | _ a =>
    cases a with
    | inr => rfl
    | inl d =>
      obtain ⟨w,rfl⟩ := radialSurj V g d
      refine (congrArg (forth V g) (fromRadial V g w)).trans ?_
      rcases w with x|⟨t,a⟩ <;> rfl

end Radial

theorem vector : ThomFamilySpec.vector.{u} := by
  intro X h V g
  have := Radial.compactBase X h
  obtain ⟨c,hc⟩ := h
  let e : space (projection V g) ≃ₜ Thom.space V g :=
    ⟨⟨Radial.forth V g, Radial.back V g,Radial.backForth V g,Radial.forthBack V g⟩,
      (Radial.forth V g).hom.continuous,(Radial.back V g).hom.continuous⟩
  exact ⟨e,rfl,fun x => ⟨Radial.zeroDisk V g x,rfl,rfl⟩,
    fun t a => ⟨Radial.ray V g t a,Radial.scaleEq V t a.val.val,rfl⟩⟩

namespace SingleRow
open JointTopology.HPages

variable (C : FilteredChain.{u}) {k : ℤ}

/-- Vanishing away from fibre degree k on the first page. -/
def Concentrated (k : ℤ) : Prop :=
  ∀ p n, n - p ≠ k → Subsingleton (C.E 1 p n)

abbrev δ (n : ℤ) := C.d (n+1) n (by omega)
abbrev dn (n : ℤ) := C.d n (n-1) rfl

lemma lower (h : Concentrated C k) (l q n : ℤ)
    (off : ∀ j, l < j → j ≤ q → n-j ≠ k) (x : C.C n)
    (hx : x ∈ C.F q n) (hd : dn C n x ∈ C.F l (n-1)) :
    ∃ y ∈ C.F q (n+1), x - δ C n y ∈ C.F l n := by
  by_cases hq : q ≤ l
  · exact ⟨0,AddSubgroup.zero_mem _,by simpa using C.mono hq n hx⟩
  have hz : x ∈ C.Z 1 q n := ⟨hx,C.mono (show l ≤ q-1 by omega) _ hd⟩
  have ht := h q n (off q (by omega) le_rfl)
  have e : (QuotientAddGroup.mk (⟨x,hz⟩ : C.Z 1 q n) : C.E 1 q n) = 0 :=
    Subsingleton.elim _ _
  have he : x ∈ C.denom 1 q n := (QuotientAddGroup.eq_zero_iff (N := C.rel 1 q n) (⟨x,hz⟩ : C.Z 1 q n)).mp e
  obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp he
  have hb' : b ∈ C.F q (n+1) := by simpa using hb.1
  change dn C n (a + δ C n b) ∈ _ at hd
  rw [map_add,show dn C n (δ C n b) = 0 from C.dd _ _ _ _ _ _,add_zero] at hd
  obtain ⟨c,hc,hh⟩ := lower h l (q-1) n (fun j h₁ h₂ => off j h₁ (by omega)) a ha.1 hd
  refine ⟨b+c,(C.F _ _).add_mem hb' (C.mono (by omega : q-1 ≤ q) _ hc),?_⟩
  change a + δ C n b - δ C n (b+c) ∈ _
  rw [map_add,← sub_sub,add_sub_cancel_right]
  exact hh
termination_by (q-l).toNat
decreasing_by omega

lemma fill (h : Concentrated C k) (q n : ℤ) (off : k < n-q)
    (x : C.C n) (hx : x ∈ C.F q n) (hd : dn C n x = 0) :
    ∃ y ∈ C.F q (n+1), δ C n y = x := by
  obtain ⟨y,hy,he⟩ := lower C h (C.lo-1) q n (fun j _ hj => by omega)
    x hx (by rw [hd]; exact AddSubgroup.zero_mem _)
  rw [C.below _ (by omega),AddSubgroup.mem_bot,sub_eq_zero] at he
  exact ⟨y,hy,he.symm⟩

abbrev reps (p n : ℤ) := C.cycles n ⊓ C.F p n

def toH (p n : ℤ) : reps C p n →+ C.homology n :=
  (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion inf_le_left)

def toE (p n : ℤ) : reps C p n →+ C.E 2 p n :=
  (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion (by
    intro x hx
    refine ⟨hx.2,?_⟩
    change dn C n x ∈ C.F (p-2) (n-1)
    rw [show dn C n x = 0 from hx.1]
    exact AddSubgroup.zero_mem _))

lemma ontoH (h : Concentrated C k) (p n : ℤ) (e : n-p = k) :
    Function.Surjective (toH C p n) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  have hx : dn C n x.val = 0 := x.property
  obtain ⟨y,_,hy⟩ := lower C h p C.hi n (fun j hj _ => by omega)
    x.val (by rw [C.above _ le_rfl]; trivial) (by rw [hx]; exact AddSubgroup.zero_mem _)
  have hc : x.val - δ C n y ∈ C.cycles n := by
    change dn C n _ = 0
    rw [map_sub,hx,show dn C n (δ C n y) = 0 from C.dd _ _ _ _ _ _,sub_zero]
  refine ⟨⟨_,hc,hy⟩,?_⟩
  apply QuotientAddGroup.eq.mpr
  exact ⟨y,show δ C n y = -(x.val - δ C n y) + x.val by abel⟩

lemma fillAt (h : Concentrated C k) (q n m : ℤ) (e : n = m-1) (off : k < n-q)
    (x : C.C n) (hx : x ∈ C.F q n) (hd : dn C n x = 0) :
    ∃ y ∈ C.F q m, C.d m n e y = x := by
  obtain rfl : m = n+1 := by omega
  exact fill C h q n off x hx hd

lemma boundaryAt (q m n : ℤ) (e : n = m-1) (y : C.C m)
    (hy : C.d m n e y ∈ C.F q n) : dn C m y ∈ C.F q (m-1) := by
  subst n
  exact hy

lemma ontoE (h : Concentrated C k) (p n : ℤ) (e : n-p = k) :
    Function.Surjective (toE C p n) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  have aux : ∃ y ∈ C.F (p-2) n, dn C n y = dn C n x.val := by
    exact fillAt C h (p-2) (n-1) n rfl (by omega) (dn C n x.val) x.property.2
      (C.dd _ _ _ _ _ _)
  obtain ⟨y,hy,he⟩ := aux
  have hc : x.val - y ∈ C.cycles n := by
    change dn C n _ = 0
    rw [map_sub,he,sub_self]
  refine ⟨⟨_,hc,(C.F _ _).sub_mem x.property.1 (C.mono (show p-2 ≤ p by omega) _ hy)⟩,?_⟩
  apply QuotientAddGroup.eq.mpr
  change -(x.val - y) + x.val ∈ C.denom 2 p n
  rw [show -(x.val - y) + x.val = y by abel]
  apply AddSubgroup.mem_sup_left
  refine ⟨C.mono (by omega : p-2 ≤ p-1) _ hy,?_⟩
  rw [show p-1-(2-1) = p-2 by omega]
  exact C.preserves _ _ _ _ hy

lemma sameKernel (h : Concentrated C k) (p n : ℤ) (e : n-p = k)
    (x : reps C p n) : toH C p n x = 0 ↔ toE C p n x = 0 := by
  change (QuotientAddGroup.mk (⟨x.val,x.property.1⟩ : C.cycles n) : C.homology n) = 0 ↔
    (QuotientAddGroup.mk (AddSubgroup.inclusion _ x : C.Z 2 p n) : C.E 2 p n) = 0
  rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff]
  change (∃ y, δ C n y = x.val) ↔ x.val ∈ C.denom 2 p n
  constructor
  · rintro ⟨y,hy⟩
    have hd : dn C (n+1) y ∈ C.F p (n+1-1) := by
      apply boundaryAt C p _ n (by omega)
      rw [show C.d (n+1) n _ _ = x.val from hy]
      exact x.property.2
    obtain ⟨z,_,hz⟩ := lower C h (p+1) C.hi (n+1) (fun j hj _ => by omega)
      y (by rw [C.above _ le_rfl]; trivial) (C.mono (by omega : p ≤ p+1) _ hd)
    apply AddSubgroup.mem_sup_right
    have hb : δ C n (y - δ C (n+1) z) = x.val := by
      rw [map_sub,show δ C n (δ C (n+1) z) = 0 from C.dd _ _ _ _ _ _,sub_zero,hy]
    refine ⟨_,⟨by rw [show p+2-1 = p+1 by omega]; exact hz,?_⟩,hb⟩
    change dn C (n+1) _ ∈ C.F (p+2-1-(2-1)) (n+1-1)
    rw [show p+2-1-(2-1) = p by omega]
    apply boundaryAt C p _ n (by omega)
    rw [show C.d (n+1) n _ _ = x.val from hb]
    exact x.property.2
  · intro hx
    obtain ⟨a,ha,_,⟨b,_,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp hx
    have hc : dn C n x.val = 0 := x.property.1
    rw [← he,map_add,C.dd,add_zero] at hc
    obtain ⟨y,_,hy⟩ := fill C h (p-1) n (by omega) a ha.1 hc
    exact ⟨y+b,by rw [map_add,hy]; exact he⟩

private theorem commonQuotient {U V W : Type u} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] (f : U →+ V) (g : U →+ W)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ i : V ≃+ W, ∀ x, i (f x) = g x := by
  have he (x y : U) : f x = f y ↔ g x = g y := by
    simpa only [map_sub,sub_eq_zero] using h (x-y)
  choose a ha using hf
  let i : V →+ W := {
    toFun := fun x => g (a x)
    map_zero' := (h _).mp (ha _)
    map_add' := fun x y => by rw [← map_add]; exact (he _ _).mp (by simp [ha]) }
  have hi (x : U) : i (f x) = g x := (he _ _).mp (ha _)
  have hb : Function.Bijective i := by
    constructor
    · intro x y hxy
      exact (ha x).symm.trans (((he _ _).mpr hxy).trans (ha y))
    · intro z
      obtain ⟨x,rfl⟩ := hg z
      exact ⟨f x, hi x⟩
  exact ⟨AddEquiv.ofBijective i hb,hi⟩

/-- The isomorphism is characterized on actual cycles, so commutation
with any filtration-preserving chain map can be checked on representatives. -/
theorem collapse (h : Concentrated C k) (p n : ℤ) (e : n-p = k) :
    ∃ i : C.homology n ≃+ C.E 2 p n, ∀ x, i (toH C p n x) = toE C p n x :=
  commonQuotient _ _ (ontoH C h p n e) (ontoE C h p n e) (sameKernel C h p n e)

end SingleRow
namespace Skeletal
open P202.Cellular CategoryTheory JointTopology.HPages OrdinarySpec
open JointTopology.Homotopy.HSerreH (incoming concreteH)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (p : C(A,X))

def inc (S : Set X) : C(TopCat.of S,X) := ⟨Subtype.val,continuous_subtype_val⟩
abbrev stage (S : Set X) := pull p (inc S)
abbrev attach (S : Set X) := comparison p (inc S)

def changeStage {S T : Set X} (h : S ⊆ T) : Square (stage p S) (stage p T) :=
  ⟨⟨fun z => ⟨(⟨z.val.1.val,h z.val.1.property⟩,z.val.2),z.property⟩,
    (((continuous_subtype_val.comp continuous_subtype_val.fst).subtype_mk _).prodMk
      continuous_subtype_val.snd).subtype_mk _⟩,
    ⟨Set.inclusion h,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩

def sectionOfFull {S : Set X} (h : ∀ x, x ∈ S) : Square p (stage p S) :=
  ⟨⟨fun a => ⟨(⟨p a,h _⟩,a),rfl⟩,
    ((p.continuous.subtype_mk _).prodMk continuous_id).subtype_mk _⟩,
    ⟨fun x => ⟨x,h x⟩,continuous_id.subtype_mk _⟩,fun _ => rfl⟩

abbrev complex := red (space p)
abbrev image (S : Set X) (n : ℤ) :=
  ((OrdinarySpec.push (attach p S).map).f n).hom.toAddMonoidHom.range

lemma image_mono {S T : Set X} (h : S ⊆ T) (n : ℤ) : image p S n ≤ image p T n := by
  rintro _ ⟨x,rfl⟩
  refine ⟨(OrdinarySpec.push (changeStage p h).map).f n x,?_⟩
  change ((OrdinarySpec.push (changeStage p h).map ≫ OrdinarySpec.push (attach p T).map).f n) x = _
  rw [Ordinary.push_comp,← functorial.2]
  rfl

lemma image_full {S : Set X} (h : ∀ x, x ∈ S) (n : ℤ) : image p S n = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨(OrdinarySpec.push (sectionOfFull p h).map).f n x,?_⟩
  change ((OrdinarySpec.push (sectionOfFull p h).map ≫ OrdinarySpec.push (attach p S).map).f n) x = x
  rw [Ordinary.push_comp,← functorial.2,show (attach p S).comp (sectionOfFull p h) =
    identity p from rfl,functorial.1]
  have eq : OrdinarySpec.push (BasedMap.id (space p)) = 𝟙 (complex p) :=
    (P202Specs.RelativeSingularChains.relativeFunctor sing).map_id
      ⟨(space p).space,{(space p).point}⟩
  rw [eq]
  rfl

variable [CWStructure X]

def fil (j n : ℤ) : AddSubgroup ((complex p).X n) :=
  if j < 0 then ⊥ else image p (skeleton X j) n

lemma dimension (X : TopCat.{u}) [CWStructure X] [Finite (Σ n, Cell X n)] :
    ∃ d : ℤ, 0 ≤ d ∧ ∀ j ≥ d, ∀ x : X, x ∈ skeleton X j := by
  obtain ⟨d,hd⟩ := (Set.finite_range (fun i : Σ n, Cell X n => i.1)).bddAbove
  refine ⟨d,by omega,?_⟩
  intro j hj x
  have hx : x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by rw [CWStructure.cover]; trivial
  obtain ⟨n,c,hc⟩ := Set.mem_iUnion₂.mp hx
  have hn : n ≤ d := hd ⟨⟨n,c⟩,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨n,by omega,Set.mem_iUnion.mpr ⟨c,hc⟩⟩

variable [Finite (Σ n, Cell X n)]

def filtered : FilteredChain.{u} where
  C n := (complex p).X n
  d n m _ := ((complex p).d n m).hom.toAddMonoidHom
  dd n m k _ _ x := by
    change ((complex p).d n m ≫ (complex p).d m k) x = 0
    rw [HomologicalComplex.d_comp_d]; rfl
  F := fil p
  mono := by
    intro j l hj n
    unfold fil
    split
    · exact bot_le
    split
    · omega
    apply image_mono
    intro x hx
    obtain ⟨i,hi,hc⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i,hi.trans hj,hc⟩
  preserves := by
    intro j n m h
    unfold fil
    split
    · exact bot_le
    let f := OrdinarySpec.push (attach p (skeleton X j)).map
    rintro _ ⟨x,rfl⟩
    refine ⟨(red (space (stage p (skeleton X j)))).d n m x,?_⟩
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.comm n m).symm) x
  lo := 0
  hi := (dimension X).choose
  below j hj n := ite_eq_left hj
  above j hj n := by
    rw [fil,ite_eq_right (not_lt.mpr ((dimension X).choose_spec.1.trans hj))]
    exact image_full p ((dimension X).choose_spec.2 j hj) n

lemma boundaryComparison (n : ℤ) :
    (filtered p).boundaries n = incoming (complex p) n := by
  ext z
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x, Subtype.ext hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩

def total (n : ℤ) : (filtered p).homology n ≃+ R (space p) n :=
  (QuotientAddGroup.quotientAddEquivOfEq (boundaryComparison p n)).trans
    (concreteH (complex p) n).symm.toLinearEquiv.toAddEquiv

theorem edge {k : ℕ} (h : SingleRow.Concentrated (filtered p) k) (i : ℤ) :
    ∃ e : R (space p) (i+k) ≃+ (filtered p).E 2 i (i+k),
      ∀ x, e (total p _ (SingleRow.toH (filtered p) i (i+k) x)) =
        SingleRow.toE (filtered p) i (i+k) x := by
  obtain ⟨e,he⟩ := SingleRow.collapse (filtered p) h i (i+k) (by omega)
  refine ⟨(total p _).symm.trans e,fun x => ?_⟩
  rw [AddEquiv.trans_apply,AddEquiv.symm_apply_apply,he]

variable {p}

def restrictSquare (s : Square p q) {S : Set X} {T : Set Y} (h : Set.MapsTo s.base S T) :
    Square (stage p S) (stage q T) :=
  ⟨⟨fun z => ⟨(⟨s.base z.val.1.val,h z.val.1.property⟩,s.total z.val.2),
      (congrArg s.base z.property).trans (s.comm _).symm⟩,
    (((s.base.continuous.comp (continuous_subtype_val.comp continuous_subtype_val.fst)).subtype_mk _).prodMk
      (s.total.continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩,
    ⟨fun z => ⟨s.base z.val,h z.property⟩,
      (s.base.continuous.comp continuous_subtype_val).subtype_mk _⟩,fun _ => rfl⟩

omit [Finite (Σ n, Cell X n)] in
lemma filteredMap [CWStructure Y] (s : Square p q)
    (hs : ∀ j : ℕ, Set.MapsTo s.base (skeleton X j) (skeleton Y j)) (j n : ℤ)
    (x : (complex p).X n) (hx : x ∈ fil p j n) :
    (OrdinarySpec.push s.map).f n x ∈ fil q j n := by
  unfold fil at *
  split at hx
  next hj =>
    rw [ite_eq_left hj,AddSubgroup.mem_bot] at *
    simp [hx]
  next hj =>
    rw [ite_eq_right hj]
    have h : Set.MapsTo s.base (skeleton X j) (skeleton Y j) := by
      simpa only [Int.toNat_of_nonneg (not_lt.mp hj)] using hs j.toNat
    obtain ⟨x,rfl⟩ := hx
    refine ⟨(OrdinarySpec.push (restrictSquare s h).map).f n x,?_⟩
    change ((OrdinarySpec.push (restrictSquare s h).map ≫
      OrdinarySpec.push (attach q (skeleton Y j)).map).f n) x =
      ((OrdinarySpec.push (attach p (skeleton X j)).map ≫ OrdinarySpec.push s.map).f n) x
    rw [Ordinary.push_comp,Ordinary.push_comp,← functorial.2,← functorial.2]
    rfl

open HomologicalComplex

def Positive {k : ℕ} (o : Orientation p k) (u : Orientation q k) (s : Square p q) : Prop :=
  ∀ x, ThomFamily.push (OnFibre s x).map k ≫ (u.localIso (s.base x)).hom = (o.localIso x).hom

omit [Finite (Σ n, Cell X n)] [CWStructure X] in
lemma liftPositive {k : ℕ} (o : Orientation p k) (u : Orientation q k)
    (s : Square p q) (hs : Positive o u s) (hq : Fibration q)
    (g : C(X,Y)) (K : s.base.Homotopy g) :
    ∃ t : Square p q, t.base = g ∧ Positive o u t ∧
      s.map.hom.HomotopicRel t.map.hom {(space p).point} := by
  obtain ⟨w,L,_,h₀,hL,h₁,_⟩ := transport q hq K
  let j : C(A,pullTotal q s.base) :=
    ⟨fun a => ⟨(p a,s.total a),(s.comm a).symm⟩,
      (p.continuous.prodMk s.total.continuous).subtype_mk _⟩
  let t : Square p q :=
    ⟨⟨fun a => L (1,j a),L.continuous.comp (continuous_const.prodMk j.continuous)⟩,g,
      fun a => (hL _ _).trans (K.map_one_left _)⟩
  refine ⟨t,rfl,?_,homotopy s t
    ⟨⟨fun z => L (z.1,j z.2),L.continuous.comp
      (continuous_fst.prodMk (j.continuous.comp continuous_snd))⟩,
      fun a => h₀ (j a),fun _ => rfl⟩ K (fun i a => hL i (j a))⟩
  intro x
  let l : C(fibre q (s.base x),pullTotal q s.base) :=
    ⟨fun b => ⟨(x,b.val),b.property.symm⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  let v : Square (atPoint q (s.base x)) (atPoint q (g x)) :=
    ⟨⟨fun b => ⟨L (1,l b),(hL _ _).trans (K.map_one_left x)⟩,
      (L.continuous.comp (continuous_const.prodMk l.continuous)).subtype_mk _⟩,.id _,fun _ => rfl⟩
  have hv := u.invariant _ _ (K.evalAt x) v
    ⟨fun z => L (z.1,l z.2),L.continuous.comp
      (continuous_fst.prodMk (l.continuous.comp continuous_snd))⟩
    (fun b => h₀ (l b)) (fun i b => hL i (l b)) (fun _ => rfl)
  have he : OnFibre t x = v.comp (OnFibre s x) := by
    have ht : (OnFibre t x).total = (v.comp (OnFibre s x)).total := by
      ext a
      exact congrArg (fun z => L (1,z)) (show j a.val = l ((OnFibre s x).total a) from
        Subtype.ext (Prod.ext a.property rfl))
    exact (by cases h : OnFibre t x; cases h' : v.comp (OnFibre s x);
              rw [h,h'] at ht; congr 1; exact Subsingleton.elim _ _)
  rw [he,functorial.2]
  unfold ThomFamily.push
  rw [← Ordinary.push_comp,homologyMap_comp,Category.assoc]
  exact (congrArg (fun a => ThomFamily.push (OnFibre s x).map k ≫ a) hv).trans (hs x)

omit [Finite (Σ n, Cell X n)] in
theorem cellular [CWStructure Y] {k : ℕ} (o : Orientation p k) (u : Orientation q k)
    (s : Square p q) (hs : Positive o u s) (hq : Fibration q) :
    ∃ t : Square p q, Positive o u t ∧ s.base.Homotopic t.base ∧
      s.map.hom.HomotopicRel t.map.hom {(space p).point} ∧
      ∀ j : ℕ, Set.MapsTo t.base (skeleton X j) (skeleton Y j) := by
  let D : Subcomplex X := ⟨fun _ => ∅,fun _ _ h => False.elim h⟩
  have hd : D.carrier = ∅ := by simp [Subcomplex.carrier,D]
  obtain ⟨g,hg,⟨K⟩⟩ := Cellular.relativeCellular D s.base (by simp [hd,Set.MapsTo])
  obtain ⟨t,ht,hp,he⟩ := liftPositive o u s hs hq g K.toHomotopy
  subst g
  exact ⟨t,hp,⟨K.toHomotopy⟩,he,hg⟩

end Skeletal
namespace Replacement
open Set P202.Cellular

def Model (X : TopCat.{u}) : Prop :=
  ∃ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))), Refinement.Poly P ∧
    Nonempty (ContinuousMap.HomotopyEquiv X ↥P)

lemma triangulate (h : Model X) :
    ∃ (n : ℕ) (K : Refinement.Mesh (EuclideanSpace ℝ (Fin n))),
      Nonempty (ContinuousMap.HomotopyEquiv X ↥(Refinement.space K)) := by
  obtain ⟨n,P,hP,hX⟩ := h
  obtain ⟨K,hK,_⟩ := Refinement.common _ P ∅ ⟨hP,finite_empty,by simp⟩
  exact ⟨n,K,by rw [hK]; exact hX⟩

lemma finiteModel (X : TopCat.{u}) [Finite X] [T2Space X] : Model X := by
  classical
  let := Fintype.ofFinite X
  let E := EuclideanSpace ℝ (Fin 1)
  let f : X → E := fun x => EuclideanSpace.single 0 ((Fintype.equivFin X x).val : ℝ)
  have hi : Function.Injective f := by
    intro x y e
    apply (Fintype.equivFin X).injective
    apply Fin.ext
    have h := congrArg (fun v : E => v 0) e
    simpa [f] using h
  let e := Equiv.ofInjective f hi
  have hc : Continuous e := continuous_of_discreteTopology
  refine ⟨1,range f,?_,⟨(e.toHomeomorphOfContinuousClosed hc
    (fun s _ => (s.toFinite.image e).isClosed)).toHomotopyEquiv⟩⟩
  refine ⟨(fun x => ({f x} : Finset E)) '' univ, (finite_univ.image _),?_⟩
  ext z
  simp [Refinement.hull]

lemma vertices (X : TopCat.{u}) [CWStructure X] [Finite (Σ n, Cell X n)]
    (h : ∀ x : X, x ∈ skeleton X 0) : Model X := by
  have : Finite (Cell X 0) := Finite.of_injective
    (fun i : Cell X 0 => (⟨0,i⟩ : Σ n, Cell X n)) (by intro i j e; simpa using e)
  let f := fun i : Cell X 0 => characteristic X 0 i ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp (h x)
    obtain rfl : m = 0 := by omega
    obtain ⟨c,z,rfl⟩ := mem_iUnion.mp hx
    exact ⟨c,congrArg (characteristic X 0 c) (Subsingleton.elim _ _)⟩
  have := Finite.of_surjective f hf
  exact finiteModel X

open Refinement Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- With domain and target in disjoint coordinate faces, extend the
simplicial vertex map linearly, fixing the target. Thicken each simplex
by adjoining all its image vertices. This works also for degeneracies. -/
def cylinder (K : Mesh E) (Q : Set E) (r : E →L[ℝ] E) :=
  Q ∪ ⋃ s ∈ K.faces, hull (s ∪ s.image r)

theorem cylinderPoly (K : Mesh E) {Q : Set E} (hq : Refinement.Poly Q) (r : E →L[ℝ] E) :
    Refinement.Poly (cylinder K Q r) := by
  obtain ⟨T,hT,rfl⟩ := hq
  exact ⟨T ∪ (fun s => s ∪ s.image r) '' K.faces,hT.union (K.fin.image _),
    by simp only [cylinder,biUnion_union,biUnion_image]⟩

lemma sourceSubset (K : Mesh E) (Q : Set E) (r : E →L[ℝ] E) :
    Refinement.space K ⊆ cylinder K Q r := by
  intro x hx
  obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
  exact Or.inr (mem_iUnion₂.mpr ⟨s,hs,convexHull_mono
    (Finset.coe_subset.mpr (Finset.subset_union_left)) hx⟩)

theorem cylinderRetract (K : Mesh E) (Q : Set E) (r : E →L[ℝ] E)
    (fix : ∀ x ∈ Q, r x = x) (maps : MapsTo r (Refinement.space K) Q) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(cylinder K Q r) ↥Q,
      (∀ z, (e z).val = r z.val) ∧ (∀ y, (e.invFun y).val = y.val) ∧
      (e.invFun.comp e.toFun).HomotopicRel (.id _) {z | z.val ∈ Q} := by
  have fact (x : E) (hx : x ∈ cylinder K Q r) :
      r x ∈ Q ∧ segment ℝ x (r x) ⊆ cylinder K Q r := by
    rcases hx with hx|hx
    · rw [fix x hx]
      refine ⟨hx,?_⟩
      rintro _ ⟨a,b,_,_,h,rfl⟩
      rw [← add_smul,h,one_smul]
      exact Or.inl hx
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
    have hs' : hull s ⊆ Refinement.space K := fun y hy => mem_iUnion₂.mpr ⟨s,hs,hy⟩
    have hi : r x ∈ hull (s.image r) := by
      have hr : r '' (↑(s ∪ s.image r) : Set E) ⊆ (↑(s.image r) : Set E) := by
        rintro _ ⟨z,hz,rfl⟩
        rcases Finset.mem_union.mp hz with hz|hz
        · exact Finset.mem_image_of_mem r hz
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
        rw [fix _ (maps (hs' (subset_convexHull ℝ _ hu)))]
        exact Finset.mem_image_of_mem r hu
      apply convexHull_mono hr
      change r x ∈ convexHull ℝ (r.toLinearMap '' (↑(s ∪ s.image r) : Set E))
      rw [← r.toLinearMap.image_convexHull]
      exact ⟨x,hx,rfl⟩
    constructor
    · unfold hull at hi
      rw [Finset.coe_image] at hi
      have hh : r x ∈ r.toLinearMap '' convexHull ℝ (s : Set E) := by
        rw [LinearMap.image_convexHull]
        exact hi
      obtain ⟨z,hz,he⟩ := hh
      exact he ▸ maps (hs' hz)
    · have hsub : hull (s.image r) ⊆ hull (s ∪ s.image r) :=
        convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right)
      exact ((convex_convexHull ℝ _).segment_subset hx (hsub hi)).trans
        (fun y hy => Or.inr (mem_iUnion₂.mpr ⟨s,hs,hy⟩))
  let f : C(↥(cylinder K Q r),↥Q) :=
    ⟨fun x => ⟨r x.val,(fact _ x.property).1⟩,
      (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(↥Q,↥(cylinder K Q r)) :=
    ⟨fun y => ⟨y.val,Or.inl y.property⟩,continuous_subtype_val.subtype_mk _⟩
  have hg : f.comp g = .id _ := ContinuousMap.ext fun y => Subtype.ext (fix _ y.property)
  have h : (g.comp f).HomotopicRel (.id _) {z | z.val ∈ Q} := by
    apply ContinuousMap.HomotopicRel.symm
    refine ⟨⟨⟨⟨fun z => ⟨(1-(z.1 : ℝ)) • z.2.val + (z.1 : ℝ) • r z.2.val,
      (fact _ z.2.property).2 ⟨_,_,sub_nonneg.mpr z.1.property.2,z.1.property.1,
        sub_add_cancel _ _,rfl⟩⟩,Continuous.subtype_mk (by fun_prop) _⟩,?_,?_⟩,?_⟩⟩
    · intro z; apply Subtype.ext; simp
    · intro z; apply Subtype.ext; simp [g,f]
    · intro t z hz
      apply Subtype.ext
      change (1-(t : ℝ)) • z.val + (t : ℝ) • r z.val = z.val
      rw [fix _ hz,← add_smul,sub_add_cancel,one_smul]
  exact ⟨⟨f,g,h.homotopic,by rw [hg]⟩,fun _ => rfl,fun _ => rfl,h⟩

end Replacement
end IndexGeometry.TOP08.ThomFamilies

namespace IndexGeometry.TOP08.ThomFamilies
open ThomFamily
variable {A X : TopCat.{u}}

lemma section_mk (D : Sectioned X) (x : X) : D.collapse (D.sec x) = D.reduced.point :=
  Quot.sound (Sectioned.SectionRel.sectionPt x)

def descend (D : Sectioned X) {U : BasedSpace.{u}} (f : C(D.total,U))
    (h : ∀ x, f (D.sec x) = U.point) : BasedMap D.reduced U := by
  let w : C(D.total ⊕ (PUnit : Type u),U) :=
    ⟨Sum.elim f (fun _ => U.point),continuous_sumElim.mpr ⟨f.continuous,continuous_const⟩⟩
  refine ⟨⟨Quot.lift w ?_,continuous_quot_lift _ w.continuous⟩,rfl⟩
  intro _ _ e
  cases e with
  | sectionPt x => exact h x

lemma sectionInd (D : Sectioned X) {P : D.reduced → Prop}
    (pt : P D.reduced.point) (mk : ∀ z, P (D.collapse z)) (z) : P z := by
  induction z using Quot.ind with
  | _ a =>
    cases a with
    | inl x => exact mk x
    | inr => exact pt

def plusInterval {Z U : TopCat.{u}} (v : C(I × Z,U)) (pt : U) : C(I × Spaces.plus Z,U) :=
  ⟨fun z => z.2.elim (fun a => v (z.1,a)) (fun _ => pt),
    ((continuous_sumElim.2 ⟨v.continuous,continuous_const⟩).comp
      Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,a|a⟩ <;> rfl)⟩

namespace FibreModel
variable (p : C(A,X))

def coneOut : BasedMap (fibreCone p).reduced (space p) := by
  let b : C(X ⊕ X,space p) :=
    ⟨Sum.elim (fun x => coneInclusion (plusMap p) (.inl x)) (fun _ => (space p).point),
      continuous_sumElim.mpr ⟨(coneInclusion _).hom.continuous.comp continuous_inl,continuous_const⟩⟩
  let v : C(I × A,space p) :=
    ⟨fun z => coneCylinder (plusMap p) (z.1,.inl z.2),
      (coneCylinder _).continuous.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩
  refine descend _ ⟨Quot.lift (Sum.elim b v) ?_,continuous_quot_lift _
    (continuous_sumElim.mpr ⟨b.continuous,v.continuous⟩)⟩ (fun _ => rfl)
  intro _ _ h
  cases h with
  | bottom a => exact coneCylinder_zero (plusMap p) (.inl a)
  | top a => exact coneCylinder_one (plusMap p) (.inl a)

def coneIn : BasedMap (space p) (fibreCone p).reduced := by
  let D := fibreCone p
  let b : BasedMap (Spaces.plus X) D.reduced :=
    ⟨⟨Sum.elim (D.collapse.comp (centre p)) (fun _ => D.reduced.point),
      continuous_sumElim.mpr ⟨(D.collapse.comp (centre p)).continuous,continuous_const⟩⟩,rfl⟩
  let v := plusInterval (Z := A) (U := D.reduced.space) (D.collapse.comp (radius p)) D.reduced.point
  refine Cofiber.glue (plusMap p) b v ?_ ?_ (fun _ => rfl)
  · rintro (a|a)
    · exact congrArg D.collapse (show radius p (0,a) = centre p (p a) from
        Quot.sound (FibreConeRel.bottom a))
    · rfl
  · rintro (a|a)
    · exact (congrArg D.collapse (show radius p (1,a) = D.sec (p a) from
        Quot.sound (FibreConeRel.top a))).trans (section_mk D _)
    · rfl

def coneEquiv : (fibreCone p).reduced ≃ₜ space p := by
  refine ⟨⟨coneOut p,coneIn p,?_,?_⟩,(coneOut p).hom.continuous,(coneIn p).hom.continuous⟩
  · intro z
    induction z using sectionInd (fibreCone p) with
    | pt => rfl
    | mk z =>
      induction z using Quot.ind with
      | _ w =>
        rcases w with (x|x)|⟨t,a⟩
        · rfl
        · exact (section_mk (fibreCone p) x).symm
        · rfl
  · intro z
    induction z using Cofiber.coneInd (plusMap p) with
    | l x => cases x <;> rfl
    | r t a =>
      cases a with
      | inl => rfl
      | inr => exact (coneCylinder_point (plusMap p) t).symm

variable (D : Sectioned X)

def suspOut : BasedMap D.suspend.reduced (suspension D.reduced) := by
  let v : C(I × D.total,suspension D.reduced) :=
    ⟨fun z => suspMk D.reduced z.1 (D.collapse z.2),
      (continuous_suspMk _).comp (continuous_fst.prodMk (D.collapse.continuous.comp continuous_snd))⟩
  refine descend _ ⟨Quot.lift (Sum.elim (fun _ => (suspension D.reduced).point) v) ?_,
    continuous_quot_lift _ (continuous_sumElim.mpr
      ⟨continuous_const,v.continuous⟩)⟩ (fun _ => rfl)
  intro _ _ h
  cases h with
  | left z => exact suspMk_eq_point (X := D.reduced) (x := D.collapse z) (.inl rfl)
  | right z => exact suspMk_eq_point (X := D.reduced) (x := D.collapse z) (.inr (.inl rfl))
  | axis t x => exact suspMk_eq_point (t := t) (.inr (.inr (section_mk D x)))

def suspIn : BasedMap (suspension D.reduced) D.suspend.reduced := by
  let v := plusInterval (Z := D.total) (U := D.suspend.reduced.space)
    (D.suspend.collapse.comp D.latitude) D.suspend.reduced.point
  let l : C(I × D.reduced,D.suspend.reduced) := liftInterval (r := D.SectionRel) v (by
    intro t _ _ h
    cases h with
    | sectionPt x =>
      exact (congrArg D.suspend.collapse (show D.latitude (t,D.sec x) = D.suspend.sec x from
        Quot.sound (.axis t x))).trans (section_mk D.suspend _))
  refine suspDesc l ?_
  rintro ⟨t,z⟩ (h|h|h)
  · change t = 0 at h
    subst t
    induction z using sectionInd D with
    | pt => rfl
    | mk a =>
      exact (congrArg D.suspend.collapse (show D.latitude (0,a) = D.suspend.sec (D.proj a) from
        Quot.sound (.left a))).trans (section_mk D.suspend _)
  · change t = 1 at h
    subst t
    induction z using sectionInd D with
    | pt => rfl
    | mk a =>
      exact (congrArg D.suspend.collapse (show D.latitude (1,a) = D.suspend.sec (D.proj a) from
        Quot.sound (.right a))).trans (section_mk D.suspend _)
  · change z = D.reduced.point at h
    subst z
    rfl

def suspEquiv : D.suspend.reduced ≃ₜ suspension D.reduced := by
  refine ⟨⟨suspOut D,suspIn D,?_,?_⟩,(suspOut D).hom.continuous,(suspIn D).hom.continuous⟩
  · intro z
    induction z using sectionInd D.suspend with
    | pt => rfl
    | mk z =>
      induction z using Quot.ind with
      | _ a =>
        rcases a with x|⟨t,z⟩
        · exact (section_mk D.suspend x).symm
        · rfl
  · intro z
    induction z using Cofiber.susInd D.reduced with
    | h t z =>
      induction z using sectionInd D with
      | pt => exact (suspMk_eq_point (X := D.reduced) (t := t) (.inr (.inr rfl))).symm
      | mk => rfl

end FibreModel

theorem quotientCone : ThomFamilySpec.quotientCone.{u} :=
  fun p => ⟨FibreModel.coneEquiv p,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem quotientSuspension : ThomFamilySpec.quotientSuspension.{u} :=
  fun D => ⟨FibreModel.suspEquiv D,rfl,fun _ _ => rfl⟩

end IndexGeometry.TOP08.ThomFamilies

namespace IndexGeometry.TOP08.ThomFamilies.Replacement
open IndexGeometry.TOP08.Refinement Set Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

lemma polyInter {P Q : Set E} (hp : Refinement.Poly P) (hq : Refinement.Poly Q) :
    Refinement.Poly (P ∩ Q) := by
  obtain ⟨T,hT,e⟩ := hp
  exact Refinement.inverseImage E E P Q id
    ⟨T,hT,e,fun _ _ => ⟨AffineMap.id ℝ E,fun _ _ => rfl⟩⟩ hq

lemma fineMesh {P : Set E} (hp : Refinement.Poly P) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Mesh E, Refinement.space K = P ∧
      ∀ s ∈ K.faces, ∀ x ∈ hull s, ∀ y ∈ hull s, dist x y < ε := by
  have small (x : E) : ∃ s : Finset E, x ∈ interior (hull s) ∧
      hull s ⊆ Metric.ball x (ε/2) := by
    obtain ⟨b,hb,hs⟩ := exists_mem_interior_convexHull_affineBasis
      (Metric.ball_mem_nhds x (half_pos hε))
    refine ⟨(finite_range b).toFinset,?_⟩
    rw [hull,Finite.coe_toFinset]
    exact ⟨hb,hs⟩
  choose U hi hu using small
  obtain ⟨t,ht⟩ := hp.compact.elim_finite_subcover (fun x => interior (hull (U x)))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,hi x⟩)
  let D := fun x => P ∩ hull (U x)
  obtain ⟨K,hK,hD⟩ := Refinement.common E P (D '' (t : Set E))
    ⟨hp,t.finite_toSet.image _,by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨polyInter hp (poly_hull _),inter_subset_left⟩⟩
  refine ⟨K,hK,?_⟩
  intro s hs x hx y hy
  have hn : s.Nonempty := by
    by_contra! h
    simp [h,hull] at hx
  have hmem : s.centroid ℝ id ∈ P := hK ▸ in_space hs (s.centroid_mem_convexHull hn)
  obtain ⟨z,hz,hc⟩ := mem_iUnion₂.mp (ht hmem)
  have hsub := hull_of_centroid_mem (hD _ ⟨z,hz,rfl⟩).1 hs hn
    (show s.centroid ℝ id ∈ D z from ⟨hmem,interior_subset hc⟩)
  exact lt_of_le_of_lt (dist_triangle_right x y z) (by
    have h₁ := Metric.mem_ball.mp (hu z (hsub hx).2)
    have h₂ := Metric.mem_ball.mp (hu z (hsub hy).2)
    linarith)

omit [FiniteDimensional ℝ E] in
lemma starCover (K : Mesh E) (x : E) (hx : x ∈ Refinement.space K) :
    ∃ v : E, ∀ s ∈ K.faces, x ∈ hull s → v ∈ s := by
  let T := {s ∈ K.faces | x ∈ hull s}
  have ht : T.Nonempty := by
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨s,hs,hx⟩
  obtain ⟨s,hs,hmin⟩ := Set.exists_min_image T Finset.card (K.fin.sep _) ht
  have hn : s.Nonempty := by
    by_contra! h
    have hx' := hs.2
    simp [h,hull] at hx'
  obtain ⟨v,hv⟩ := hn
  refine ⟨v,?_⟩
  intro t ht hxt
  have hsub : s ∩ t ⊆ s := Finset.inter_subset_left
  have hm : s ∩ t ∈ T :=
    ⟨K.down hs.1 hsub,by rw [← K.meet _ hs.1 _ ht]; exact ⟨hs.2,hxt⟩⟩
  have he := Finset.eq_of_subset_of_card_le hsub (hmin _ hm)
  exact Finset.mem_inter.mp (he.symm ▸ hv : v ∈ s ∩ t) |>.2

def openStar (K : Mesh E) (v : E) :=
  (⋃ s ∈ {s ∈ K.faces | v ∉ s}, hull s)ᶜ

omit [FiniteDimensional ℝ E] in
lemma starOpen (K : Mesh E) (v : E) : IsOpen (openStar K v) :=
  ((K.fin.sep (fun s => v ∉ s)).isClosed_biUnion
    (fun s _ => (poly_hull s).compact.isClosed)).isOpen_compl

lemma affineVertices (K : Mesh E) (f : E → F) (s : Finset E) (hs : s ∈ K.faces) :
    ∃ l : E →ᵃ[ℝ] F, Set.EqOn l f s := by
  obtain ⟨t,hst,ht,htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top (K.indep s hs)
  let b : AffineBasis (↥t) ℝ E := ⟨Subtype.val,ht,by rw [Subtype.range_coe,htop]⟩
  have := b.finite
  let := Fintype.ofFinite (↥t)
  let a (i : ↥t) : E →ᵃ[ℝ] F :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (f (b i))).toAffineMap.comp (b.coord i)
  have sum (s : Finset (↥t)) (x : E) : (∑ i ∈ s, a i) x = ∑ i ∈ s, b.coord i x • f (b i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
      rfl
  refine ⟨∑ i, a i,?_⟩
  intro x hx
  let j : ↥t := ⟨x,hst hx⟩
  change (∑ i, a i) (b j) = f (b j)
  rw [sum]
  simp [b.coord_apply]

lemma interpolate (K : Mesh E) (f : E → F) :
    ∃ g : E → F, OnFaces K g ∧ ContinuousOn g (Refinement.space K) ∧
      ∀ s ∈ K.faces, Set.EqOn g f s := by
  choose! L h using affineVertices K f
  have aux (x : E) : ∃ y : F, ∀ s ∈ K.faces, x ∈ hull s → y = L s x := by
    by_cases hx : x ∈ Refinement.space K
    · obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
      refine ⟨L s x,?_⟩
      intro t ht hxt
      have ha : Set.EqOn (L s) (L t) (↑(s ∩ t) : Set E) := by
        intro v hv
        obtain ⟨hs',ht'⟩ := Finset.mem_inter.mp hv
        exact (h s hs hs').trans (h t ht ht').symm
      apply AffineMap.eqOn_affineSpan ha
      apply convexHull_subset_affineSpan
      change x ∈ hull (s ∩ t)
      rw [← K.meet s hs t ht]
      exact ⟨hx,hxt⟩
    · exact ⟨0,fun _ hs hx' => (hx (in_space hs hx')).elim⟩
  choose g hg using aux
  refine ⟨g,fun s hs => ⟨L s,fun _ hx => hg _ _ hs hx⟩,?_,
    fun s hs v hv => (hg v s hs (subset_convexHull ℝ _ hv)).trans (h s hs hv)⟩
  have := K.fin.to_subtype
  rw [Refinement.space,← Set.iUnion_subtype (fun s => s ∈ K.faces) (fun s => hull s.val)]
  apply (locallyFinite_of_finite (fun s : K.faces => hull s.val)).continuousOn_iUnion (fun s => (poly_hull s.val).compact.isClosed)
  intro s
  exact (L s.val).continuous_of_finiteDimensional.continuousOn.congr
    (fun x hx => hg x s.val s.property hx)

/-- A fine straight mesh and a simplicial approximation. The segment
condition specifies the homotopy in the target, including on shared faces. -/
theorem approximate {P : Set E} (hp : Refinement.Poly P) (L : Mesh F)
    (f : E → F) (hf : ContinuousOn f P) (hm : MapsTo f P (Refinement.space L)) :
    ∃ (K : Mesh E) (g : E → F), Refinement.space K = P ∧ OnFaces K g ∧
      ContinuousOn g P ∧ (∀ s ∈ K.faces, s.image g ∈ L.faces) ∧
      ∀ x ∈ P, segment ℝ (f x) (g x) ⊆ Refinement.space L := by
  let U : F → Set P := fun v => (P.domRestrict f) ⁻¹' openStar L v
  have ho (v : F) : IsOpen (U v) :=
    (starOpen L v).preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  have hcov : (univ : Set P) ⊆ ⋃ v, U v := by
    intro x _
    obtain ⟨v,hv⟩ := starCover L _ (hm x.property)
    refine mem_iUnion.mpr ⟨v,?_⟩
    intro he
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp he
    exact hs.2 (hv _ hs.1 hx)
  have := isCompact_iff_compactSpace.mp hp.compact
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hcov
  obtain ⟨K,hK,hsmall⟩ := fineMesh hp hδ
  choose! a ha using hd
  let b : E → F := fun x => if h : x ∈ P then a ⟨x,h⟩ else 0
  obtain ⟨g,hg,hc,he⟩ := interpolate K b
  have carrier (s : Finset E) (hs : s ∈ K.faces) (x : E) (hx : x ∈ hull s) :
      ∃ t ∈ L.faces, f x ∈ hull t ∧ s.image g ⊆ t := by
    have hxs : x ∈ P := hK ▸ in_space hs hx
    obtain ⟨t,ht,hxt⟩ := mem_iUnion₂.mp (hm hxs)
    refine ⟨t,ht,hxt,?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    have hzs : z ∈ hull s := subset_convexHull ℝ _ hz
    have hzp : z ∈ P := hK ▸ in_space hs hzs
    rw [he s hs hz,show b z = a ⟨z,hzp⟩ by simp [b,hzp]]
    by_contra hn
    have hu : (⟨x,hxs⟩ : P) ∈ U (a ⟨z,hzp⟩) :=
      ha _ (mem_univ _) (Metric.mem_ball.mpr (hsmall s hs x hx z hzs))
    exact hu (mem_iUnion₂.mpr ⟨t,⟨ht,hn⟩,hxt⟩)
  refine ⟨K,g,hK,hg,hK ▸ hc,?_,?_⟩
  · intro s hs
    rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simpa using L.empty
    obtain ⟨t,ht,_,hst⟩ := carrier s hs x (subset_convexHull ℝ _ hx)
    exact L.down ht hst
  · intro x hx
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp (show x ∈ Refinement.space K from hK.symm ▸ hx)
    obtain ⟨t,ht,hxt,hst⟩ := carrier s hs x hx
    have hgt : g x ∈ hull (s.image g) := by rw [← hg.image hs]; exact ⟨x,hx,rfl⟩
    exact ((convex_convexHull ℝ _).segment_subset hxt (hull_mono hst hgt)).trans (in_space ht)


/-- Realize the simplicial approximation on a graph at height one. The
projection kills the source coordinates and height and fixes the target.
The zero-height face can be used for the next attachment. -/
def graphLift (g : E → F) (x : E) : E × F × ℝ := (x,g x,1)

def floorInc (E : Type) [NormedAddCommGroup E] (y : F) : E × F × ℝ := (0,y,0)

def floorProj (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E × F × ℝ) →L[ℝ] (E × F × ℝ) :=
  (0 : (E × F × ℝ) →L[ℝ] E).prod
    (((ContinuousLinearMap.fst ℝ F ℝ).comp (ContinuousLinearMap.snd ℝ E (F × ℝ))).prod 0)

omit [FiniteDimensional ℝ E] in
lemma onGraph {K : Mesh E} {g : E → F} (hg : OnFaces K g) :
    OnFaces K (graphLift g) := by
  intro s hs
  obtain ⟨a,ha⟩ := hg s hs
  exact ⟨(AffineMap.id ℝ E).prod (a.prod (AffineMap.const ℝ E (1 : ℝ))),
    fun x hx => congrArg (fun y => (x,y,(1 : ℝ))) (ha hx)⟩

omit [FiniteDimensional ℝ E] in
lemma polyFloor (L : Mesh F) : Refinement.Poly (floorInc E '' Refinement.space L) := by
  apply Refinement.Poly.image
  exact ⟨L.faces,L.fin,rfl,fun s _ =>
    ⟨(AffineMap.const ℝ F (0 : E)).prod ((AffineMap.id ℝ F).prod (AffineMap.const ℝ F (0 : ℝ))),
      fun _ _ => rfl⟩⟩

theorem mappingCylinder {P : Set E} (hp : Refinement.Poly P) (L : Mesh F)
    (f : C(↥P,↥(Refinement.space L))) :
    ∃ (M : Set (E × F × ℝ)) (j : C(↥P,↥M))
      (e : ContinuousMap.HomotopyEquiv ↥M ↥(Refinement.space L)),
      Refinement.Poly M ∧ Refinement.Poly (Subtype.val '' range j) ∧
      (∀ x, (j x).val.1 = x.val ∧ (j x).val.2.2 = 1) ∧
      (∀ y, (e.invFun y).val = floorInc E y.val) ∧
      (∀ z : M, z.val.2.2 ≤ 1) ∧ (e.toFun.comp j).Homotopic f := by
  let a : E → F := fun x => if h : x ∈ P then (f ⟨x,h⟩).val else 0
  have ha (x : ↥P) : a x.val = (f x).val := dite_eq_left x.property
  have ac : ContinuousOn a P := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp f.continuous).congr (fun x => (ha x).symm))
  have am : MapsTo a P (Refinement.space L) := fun x hx => by
    rw [show a x = _ from ha ⟨x,hx⟩]; exact (f ⟨x,hx⟩).property
  obtain ⟨K,g,hK,hg,hc,_,hseg⟩ := approximate hp L a ac am
  have inj : InjOn (graphLift g) (Refinement.space K) :=
    fun _ _ _ _ e => congrArg Prod.fst e
  let D := pushMesh (onGraph hg) inj
  have hD : Refinement.space D = graphLift g '' P :=
    (space_push (onGraph hg) inj).trans (congrArg (Set.image (graphLift g)) hK)
  let Q := floorInc E '' Refinement.space L
  let r := floorProj E F
  let M := cylinder D Q r
  have fix : ∀ x ∈ Q, r x = x := by rintro _ ⟨y,_,rfl⟩; rfl
  have hm : MapsTo r (Refinement.space D) Q := by
    rw [hD]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨g x,hseg x hx (right_mem_segment ℝ _ _),rfl⟩
  obtain ⟨u,hu,hv,_⟩ := cylinderRetract D Q r fix hm
  let b : ↥Q ≃ₜ ↥(Refinement.space L) :=
    { toFun := fun z => ⟨z.val.2.1,by obtain ⟨z,y,hy,rfl⟩ := z; exact hy⟩
      invFun := fun y => ⟨floorInc E y.val,y.val,y.property,rfl⟩
      left_inv := by rintro ⟨_,y,_,rfl⟩; rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.snd.fst.subtype_mk (by rintro ⟨_,y,hy,rfl⟩; exact hy)
      continuous_invFun := (continuous_const.prodMk
        (continuous_subtype_val.prodMk continuous_const)).subtype_mk (fun y => ⟨y.val,y.property,rfl⟩) }
  let e := u.trans b.toHomotopyEquiv
  let j : C(↥P,↥M) :=
    ⟨fun x => ⟨graphLift g x.val,sourceSubset D Q r
      (hD.symm ▸ (show graphLift g x.val ∈ graphLift g '' P from ⟨x.val,x.property,rfl⟩))⟩,
      (continuous_subtype_val.prodMk ((continuousOn_iff_continuous_domRestrict.mp hc).prodMk
        continuous_const)).subtype_mk _⟩
  refine ⟨M,j,e,cylinderPoly D (polyFloor L) r,?_,fun _ => ⟨rfl,rfl⟩,
    fun y => hv (b.symm y),?_,?_⟩
  · have he : Subtype.val '' range j = Refinement.space D := by
      rw [hD]
      ext z
      constructor
      · rintro ⟨_,⟨x,rfl⟩,rfl⟩
        exact ⟨x.val,x.property,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨_,⟨⟨x,hx⟩,rfl⟩,rfl⟩
    rw [he]
    exact poly_space D
  · rintro ⟨z,hz⟩
    rcases hz with h|h
    · obtain ⟨y,_,rfl⟩ := h
      exact zero_le_one
    obtain ⟨s,hs,hsz⟩ := mem_iUnion₂.mp h
    let l := (LinearMap.snd ℝ E (F × ℝ)).comp (LinearMap.id)
    have sub : (↑(s ∪ s.image r) : Set (E × F × ℝ)) ⊆ {w | w.2.2 ≤ 1} := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw|hw
      · have hw' := in_space hs (subset_convexHull ℝ _ hw)
        rw [hD] at hw'
        obtain ⟨x,_,rfl⟩ := hw'
        exact (le_refl (1 : ℝ))
      · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
        exact (zero_le_one : (0 : ℝ) ≤ 1)
    have cv : Convex ℝ {w : E × F × ℝ | w.2.2 ≤ 1} :=
      (convex_Iic (𝕜 := ℝ) (1 : ℝ)).linear_preimage ((LinearMap.snd ℝ F ℝ).comp l)
    have hz : z ∈ {w : E × F × ℝ | w.2.2 ≤ 1} := by
      apply convexHull_min sub cv
      convert hsz using 1
      unfold hull
      congr 1
      ext
      simp
    exact hz
  · have he (x : ↥P) : (e.toFun (j x)).val = g x.val :=
      congrArg (fun z : E × F × ℝ => z.2.1) (hu (j x))
    apply ContinuousMap.Homotopic.symm
    have hseg' (x : ↥P) : segment ℝ (f x).val (e.toFun (j x)).val ⊆ Refinement.space L := by
      rw [he,← ha]
      exact hseg _ x.property
    refine ⟨⟨⟨fun z => ⟨(1-(z.1 : ℝ)) • (f z.2).val + (z.1 : ℝ) • (e.toFun (j z.2)).val,
      hseg' z.2 ⟨_,_,sub_nonneg.mpr z.1.property.2,z.1.property.1,sub_add_cancel _ _,rfl⟩⟩,
      Continuous.subtype_mk (by fun_prop) _⟩,?_,?_⟩⟩
    · intro x; apply Subtype.ext; simp
    · intro x; apply Subtype.ext; simp

end IndexGeometry.TOP08.ThomFamilies.Replacement

namespace IndexGeometry.TOP08.ThomFamilies.Attachment
open ThomFamily
variable {A X Y : TopCat.{u}} (p : C(A,X)) {Z : Type u} [TopologicalSpace Z]

def node : C(X,space p) :=
  ⟨fun x => coneInclusion (plusMap p) (.inl x),
    (coneInclusion _).hom.continuous.comp continuous_inl⟩

def line : C(I × A,space p) :=
  ⟨fun z => coneCylinder (plusMap p) (z.1,.inl z.2),
    (coneCylinder _).continuous.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩

lemma line_zero (a : A) : line p (0,a) = node p (p a) :=
  coneCylinder_zero (plusMap p) (.inl a)
lemma line_one (a : A) : line p (1,a) = (space p).point :=
  coneCylinder_one (plusMap p) (.inl a)

lemma ind {P : space p → Prop} (pt : P (space p).point) (b : ∀ x, P (node p x))
    (l : ∀ t a, P (line p (t,a))) (z) : P z := by
  induction z using Cofiber.coneInd (plusMap p) with
  | l x => cases x with
    | inl x => exact b x
    | inr => exact pt
  | r t a => cases a with
    | inl a => exact l t a
    | inr => rw [show coneCylinder (plusMap p) (t,.inr _) = (space p).point from
        coneCylinder_point (plusMap p) t]; exact pt

def glue (b : C(X,Z)) (z : Z) (l : C(I × A,Z))
    (h₀ : ∀ a, l (0,a) = b (p a)) (h₁ : ∀ a, l (1,a) = z) : C(space p,Z) := by
  let f : BasedMap (Spaces.plus X) (based Z z) :=
    ⟨⟨Sum.elim b (fun _ => z),continuous_sumElim.mpr ⟨b.continuous,continuous_const⟩⟩,rfl⟩
  exact (Cofiber.glue (plusMap p) f (plusInterval (Z := A) (U := TopCat.of Z) l z)
    (by rintro (a|a); exact h₀ a; rfl) (by rintro (a|a); exact h₁ a; rfl) (fun _ => rfl)).hom

lemma deform {f g : C(space p,Z)} (b : C(I × X,Z)) (z : Z) (l : C(I × I × A,Z))
    (h₀ : ∀ i a, l (i,0,a) = b (i,p a)) (h₁ : ∀ i a, l (i,1,a) = z)
    (fb : ∀ x, b (0,x) = f (node p x)) (gb : ∀ x, b (1,x) = g (node p x))
    (fz : f (space p).point = z) (gz : g (space p).point = z)
    (fl : ∀ t a, l (0,t,a) = f (line p (t,a))) (gl : ∀ t a, l (1,t,a) = g (line p (t,a))) :
    f.Homotopic g := by
  let H := glue p (b.comp ⟨Prod.swap,continuous_swap⟩).curry (ContinuousMap.const I z) (l.comp ⟨Prod.swap,continuous_swap⟩).curry
    (fun a => ContinuousMap.ext fun i => h₀ i a) (fun a => ContinuousMap.ext fun i => h₁ i a)
  refine ⟨⟨(H.uncurry.comp ⟨Prod.swap,continuous_swap⟩),?_,?_⟩⟩
  · exact ind p fz.symm fb fl
  · exact ind p gz.symm gb gl

variable [LocallyCompactSpace A]
abbrev tip (z : Z) := ContinuousMap.const A z

def spoke : Path ((node p).comp p) (tip (A := A) (space p).point) :=
  ⟨(line p).curry,ContinuousMap.ext (line_zero p),ContinuousMap.ext (line_one p)⟩

def out (b : C(X,Z)) (z : Z) (l : Path (b.comp p) (tip (A := A) z)) : C(space p,Z) :=
  glue p b z l.toContinuousMap.uncurry
    (fun a => DFunLike.congr_fun l.source a) (fun a => DFunLike.congr_fun l.target a)

lemma out_id : out p (node p) (space p).point (spoke p) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  exact ind p rfl (fun _ => rfl) (fun _ _ => rfl)

lemma out_path (b : C(X,Z)) (z : Z) {l m : Path (b.comp p) (tip (A := A) z)}
    (h : l.Homotopic m) : (out p b z l).Homotopic (out p b z m) := by
  obtain ⟨H⟩ := h
  let L : C(I × I × A,Z) :=
    ⟨fun w => H (w.1,w.2.1) w.2.2,by fun_prop⟩
  exact deform p ⟨fun w => b w.2,b.continuous.comp continuous_snd⟩ z L
    (fun i a => DFunLike.congr_fun (H.source i) a)
    (fun i a => DFunLike.congr_fun (H.target i) a)
    (fun _ => rfl) (fun _ => rfl) rfl rfl
    (fun t a => DFunLike.congr_fun (H.map_zero_left t) a)
    (fun t a => DFunLike.congr_fun (H.map_one_left t) a)

def along {b c : C(X,Z)} (h : b.Homotopy c) : Path (b.comp p) (c.comp p) :=
  ⟨⟨fun i => (h.curry i).comp p,(ContinuousMap.continuous_precomp p).comp h.curry.continuous⟩,
    ContinuousMap.ext fun a => h.map_zero_left (p a), ContinuousMap.ext fun a => h.map_one_left (p a)⟩

lemma out_along {b c : C(X,Z)} (h : b.Homotopy c) (z : Z)
    (l : Path (c.comp p) (tip (A := A) z)) :
    (out p b z ((along p h).trans l)).Homotopic (out p c z l) := by
  let d := along p h
  let cut (i : I) : Path (d i) (c.comp p) :=
    ⟨⟨fun t => d (max i t),d.continuous.comp (continuous_const.max continuous_id)⟩,
      by change d (max i 0) = d i; rw [max_eq_left unitInterval.nonneg'],
      by change d (max i 1) = _; rw [max_eq_right unitInterval.le_one']; exact d.target⟩
  have hv : Continuous (fun w : I × I => ((cut w.1).trans l) w.2) :=
    Path.trans_continuous_family cut
      (d.continuous.comp (continuous_fst.max continuous_snd)) (fun _ => l)
      (l.continuous.comp continuous_snd)
  let L : C(I × I × A,Z) :=
    ⟨fun w => ((cut w.1).trans l) w.2.1 w.2.2,
      (hv.comp (continuous_fst.prodMk continuous_snd.fst)).eval continuous_snd.snd⟩
  apply ContinuousMap.Homotopic.trans _ (out_path p c z (Path.Homotopic.refl_trans l))
  refine deform p h.toContinuousMap z L
    (fun i a => DFunLike.congr_fun ((cut i).trans l).source a)
    (fun i a => DFunLike.congr_fun ((cut i).trans l).target a)
    (fun x => h.map_zero_left x) (fun x => h.map_one_left x) rfl rfl ?_ ?_
  · intro t a
    change ((cut 0).trans l) t a = (d.trans l) t a
    simp only [Path.trans_apply,cut,Path.coe_mk_mk,max_eq_right unitInterval.nonneg']
  · intro t a
    change ((cut 1).trans l) t a = ((Path.refl _).trans l) t a
    simp only [Path.trans_apply,cut,Path.coe_mk_mk,max_eq_left unitInterval.le_one',
      Path.refl_apply,d.target]


def post {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    (f : C(U,V)) : C(C(A,U),C(A,V)) :=
  ⟨ContinuousMap.comp f,ContinuousMap.continuous_postcomp _⟩

variable {p} {q : C(A,Y)}

def extend (b : C(X,Y)) (l : Path (b.comp p) q) : C(space p,space q) :=
  out p ((node q).comp b) (space q).point
    ((l.map (post (A := A) (node q)).continuous).trans (spoke q))

lemma comp_extend (b : C(X,Y)) (l : Path (b.comp p) q) (f : C(space q,Z)) :
    f.comp (extend b l) =
      out p ((f.comp (node q)).comp b) (f (space q).point)
        ((l.map (post (A := A) (f.comp (node q))).continuous).trans
          ((spoke q).map (post (A := A) f).continuous)) := by
  apply ContinuousMap.ext
  refine ind p ?_ ?_ ?_
  · rfl
  · intro x; rfl
  intro t a
  have e := Path.map_trans (l.map (post (A := A) (node q)).continuous) (spoke q)
    (post (A := A) f).continuous
  exact congrArg (fun m => m t a) e

lemma extend_left (e : ContinuousMap.HomotopyEquiv X Y) (l : Path (e.toFun.comp p) q) :
    ∃ m : Path (e.invFun.comp q) p,
      ((extend e.invFun m).comp (extend e.toFun l)).Homotopic (ContinuousMap.id _) := by
  obtain ⟨H⟩ := e.left_inv
  let a := l.map (post (A := A) e.invFun).continuous
  let b := along p H
  let m := a.symm.trans b
  refine ⟨m,?_⟩
  let N := post (A := A) (node p)
  have cancel : (a.trans m).Homotopic b :=
    (Path.Homotopic.trans_assoc a a.symm b).symm.trans
      (((Path.Homotopic.trans_symm a).hcomp (.refl b)).trans (Path.Homotopic.refl_trans b))
  have hc := cancel.map N
  rw [Path.map_trans] at hc
  let K := (ContinuousMap.Homotopy.refl (node p)).comp H
  have h := out_along p K (space p).point (spoke p)
  have h' : ((a.map N.continuous).trans ((m.map N.continuous).trans (spoke p))).Homotopic
      ((b.map N.continuous).trans (spoke p)) :=
    (Path.Homotopic.trans_assoc _ _ _).symm.trans (hc.hcomp (.refl _))
  rw [comp_extend,← out_id p]
  exact (out_path p _ _ h').trans h

theorem invariance (e : ContinuousMap.HomotopyEquiv X Y) (h : (e.toFun.comp p).Homotopic q) :
    Nonempty (ContinuousMap.HomotopyEquiv (space p) (space q)) := by
  obtain ⟨H⟩ := h
  let l : Path (e.toFun.comp p) q :=
    ⟨H.curry,ContinuousMap.ext H.map_zero_left,ContinuousMap.ext H.map_one_left⟩
  obtain ⟨m,hm⟩ := extend_left e l
  obtain ⟨n,hn⟩ := extend_left e.symm m
  let f := extend e.toFun l
  let g := extend e.invFun m
  let r := extend e.toFun n
  have hr : r.Homotopic f :=
    ((ContinuousMap.Homotopic.refl r).comp hm.symm).trans (hn.comp (.refl f))
  exact ⟨⟨f,g,hm,(hr.symm.comp (.refl g)).trans hn⟩⟩

end IndexGeometry.TOP08.ThomFamilies.Attachment

namespace IndexGeometry.TOP08.ThomFamilies.Attachment
open ThomFamily
variable {A X : TopCat.{u}} (p : C(A,X)) {Z : Type u} [TopologicalSpace Z]

lemma casesCone {P : space p → Prop} (pt : P (space p).point) (b : ∀ x, P (node p x))
    (l : ∀ t a, 0 < t → t < 1 → P (line p (t,a))) (z) : P z := by
  refine ind p pt b ?_ z
  intro t a
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with h|h
  · rw [← h,line_zero]; exact b _
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with ht|ht
  · rw [ht,line_one]; exact pt
  exact l t a h ht

/-- Recognition of a one-cell adjunction by compactness. The cylinder
may have arbitrary identifications at its attaching end. -/
theorem recognize [CompactSpace X] [CompactSpace A] [T2Space Z]
    (b : C(X,Z)) (z : Z) (l : C(I × A,Z))
    (h₀ : ∀ a, l (0,a) = b (p a)) (h₁ : ∀ a, l (1,a) = z)
    (hb : Function.Injective b) (hz : ∀ x, b x ≠ z)
    (hl : ∀ t a, 0 < t → t < 1 → l (t,a) ≠ z ∧ (∀ x, l (t,a) ≠ b x))
    (hi : ∀ t a s c, 0 < t → t < 1 → 0 < s → s < 1 →
      l (t,a) = l (s,c) → t = s ∧ a = c)
    (hc : ∀ w, w = z ∨ (∃ x, b x = w) ∨ ∃ t a, l (t,a) = w) :
    Nonempty (space p ≃ₜ Z) := by
  let f := glue p b z l h₀ h₁
  have hf : Function.Injective f := by
    intro v w
    induction v using casesCone p generalizing w with
    | pt =>
      induction w using casesCone p with
      | pt => exact fun _ => rfl
      | b x => exact fun h => (hz x h.symm).elim
      | l t a h k => exact fun e => ((hl t a h k).1 e.symm).elim
    | b x =>
      induction w using casesCone p with
      | pt => exact fun e => (hz x e).elim
      | b y => exact fun e => congrArg (node p) (hb e)
      | l t a h k => exact fun e => ((hl t a h k).2 x e.symm).elim
    | l t a h k =>
      induction w using casesCone p with
      | pt => exact fun e => ((hl t a h k).1 e).elim
      | b x => exact fun e => ((hl t a h k).2 x e).elim
      | l s c h' k' =>
        intro e
        obtain ⟨rfl,rfl⟩ := hi t a s c h k h' k' e
        rfl
  have hs : Function.Surjective f := by
    intro w
    rcases hc w with rfl|⟨x,rfl⟩|⟨t,a,rfl⟩
    · exact ⟨(space p).point,rfl⟩
    · exact ⟨node p x,rfl⟩
    · exact ⟨line p (t,a),rfl⟩
  have : CompactSpace (space p) := by
    change CompactSpace (Quot (coneRel (plusMap p)))
    have : CompactSpace (Spaces.plus A) := inferInstanceAs (CompactSpace (A ⊕ (PUnit : Type u)))
    have : CompactSpace (Spaces.plus X) := inferInstanceAs (CompactSpace (X ⊕ (PUnit : Type u)))
    infer_instance
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf,hs⟩) f.continuous⟩

end IndexGeometry.TOP08.ThomFamilies.Attachment

namespace IndexGeometry.TOP08.ThomFamilies.Replacement
open IndexGeometry.TOP08.Refinement Set Classical P202.Cellular ThomFamily
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma polyAffine {P : Set E} (h : Refinement.Poly P) (f : E →ᵃ[ℝ] F) :
    Refinement.Poly (f '' P) := by
  obtain ⟨T,hT,he⟩ := h
  exact Refinement.Poly.image ⟨T,hT,he,fun _ _ => ⟨f,Set.eqOn_refl _ _⟩⟩

lemma polyUnion {P Q : Set E} (h : Refinement.Poly P) (k : Refinement.Poly Q) :
    Refinement.Poly (P ∪ Q) := by
  obtain ⟨T,hT,rfl⟩ := h
  obtain ⟨U,hU,rfl⟩ := k
  exact ⟨T ∪ U,hT.union hU,biUnion_union _ _ _⟩

lemma polyFamily {ι : Type} [Finite ι] (S : ι → Set E)
    (h : ∀ i, Refinement.Poly (S i)) : Refinement.Poly (⋃ i, S i) := by
  choose T hT he using h
  refine ⟨⋃ i, T i,finite_iUnion hT,?_⟩
  ext x
  simp only [← he,mem_iUnion]
  exact ⟨fun ⟨s,⟨i,hi⟩,hx⟩ => ⟨i,s,hi,hx⟩,fun ⟨i,s,hi,hx⟩ => ⟨s,⟨i,hi⟩,hx⟩⟩

lemma polyPoint (x : E) : Refinement.Poly {x} := by
  simpa [hull] using poly_hull ({x} : Finset E)

lemma sphereModel (n : ℕ) :
    ∃ P : Set (EuclideanSpace ℝ (Fin n)), Refinement.Poly P ∧ Nonempty (↥P ≃ₜ ↥(Sphere n)) := by
  let V := EuclideanSpace ℝ (Fin n)
  obtain ⟨b,hb,_⟩ := exists_mem_interior_convexHull_affineBasis
    (s := (univ : Set V)) (x := (0 : V)) Filter.univ_mem
  let Q := convexHull ℝ (range b)
  have hQ : Refinement.Poly Q := by
    simpa [hull] using poly_hull (finite_range b).toFinset
  have he : frontier Q = ⋃ i, Q ∩ (b.coord i) ⁻¹' ({0} : Set ℝ) := by
    rw [frontier,hQ.compact.isClosed.closure_eq]
    unfold Q
    rw [b.interior_convexHull,b.convexHull_eq_nonneg_coord]
    ext x
    simp only [mem_sdiff,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
    constructor
    · rintro ⟨hx,h⟩
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,hx,le_antisymm hi (hx i)⟩
    · rintro ⟨i,hx,hi⟩
      exact ⟨hx,fun h => (h i).ne' hi⟩
  obtain ⟨e,_,_,hs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (range b)) ⟨_,hb⟩ hQ.compact.isBounded
  refine ⟨frontier Q,?_,⟨(e.image _).trans (Homeomorph.setCongr hs)⟩⟩
  rw [he]
  apply polyFamily
  intro i
  obtain ⟨T,hT,hT'⟩ := hQ
  exact Refinement.inverseImage V ℝ Q {0} (b.coord i)
    ⟨T,hT,hT',fun _ _ => ⟨_,Set.eqOn_refl _ _⟩⟩ (polyPoint _)

lemma fromPoly [FiniteDimensional ℝ E] {P : Set E} (hp : Refinement.Poly P)
    {X : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv X ↥P) : Model X := by
  let n := Module.finrank ℝ E
  obtain ⟨l⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [n])
  exact ⟨n,l '' P,polyAffine hp l.toLinearEquiv.toLinearMap.toAffineMap,
    ⟨e.trans (l.toHomeomorph.image P).toHomotopyEquiv⟩⟩

def coned (P : Set E) (a : E) := insert a (⋃ x ∈ P, segment ℝ a x)

lemma polyConed {P : Set E} (h : Refinement.Poly P) (a : E) :
    Refinement.Poly (coned P a) := by
  obtain ⟨T,hT,rfl⟩ := h
  let U := (fun s : Finset E => insert a s) '' T
  refine ⟨insert {a} U,(hT.image _).insert _,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
    rcases hs with rfl|⟨s,hs,rfl⟩
    · exact Or.inl (by simpa [hull] using hx)
    rcases s.eq_empty_or_nonempty with rfl|hn
    · exact Or.inl (by simpa [hull] using hx)
    rw [hull,Finset.coe_insert,convexHull_insert (Finset.coe_nonempty.mpr hn),
      convexJoin_singleton_left] at hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
    exact Or.inr (mem_iUnion₂.mpr ⟨y,mem_iUnion₂.mpr ⟨s,hs,hy⟩,hxy⟩)
  · rintro (rfl|hx)
    · exact mem_iUnion₂.mpr ⟨{x},Or.inl rfl,by simp [hull]⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
    obtain ⟨s,hs,hy⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion₂.mpr ⟨insert a s,Or.inr ⟨s,hs,rfl⟩,?_⟩
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _
      (Finset.mem_insert_self _ _)) (hull_mono (Finset.subset_insert _ _) hy) hxy


def foot (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E →ᵃ[ℝ] E × ℝ :=
  (AffineMap.id ℝ E).prod (AffineMap.const ℝ E 0)

variable {A X : TopCat.{u}} [CompactSpace A] [CompactSpace X]

theorem embeddedCone [FiniteDimensional ℝ E] (p : C(A,X)) (v : C(X,E))
    (hi : Function.Injective p) (hv : Function.Injective v)
    (hX : Refinement.Poly (range v)) (hp : Refinement.Poly (v '' range p)) :
    Model (TopCat.of (ThomFamily.space p)) := by
  let B := foot E '' range v
  let S := foot E '' (v '' range p)
  let a : E × ℝ := (0,1)
  let P := B ∪ coned S a
  have hP : Refinement.Poly P := polyUnion (polyAffine hX (foot E))
    (polyConed (polyAffine hp (foot E)) a)
  let Z := ULift.{u} ↥P
  let base : C(X,Z) :=
    ⟨fun x => ⟨⟨(v x,0),Or.inl ⟨_,⟨x,rfl⟩,rfl⟩⟩⟩,
      continuous_uliftUp.comp ((v.continuous.prodMk continuous_const).subtype_mk _)⟩
  let z : Z := ⟨⟨a,Or.inr (Or.inl rfl)⟩⟩
  have ray (t : I) (x : A) : ((1-(t : ℝ)) • v (p x),(t : ℝ)) ∈ P := by
    refine Or.inr (Or.inr (mem_iUnion₂.mpr ⟨(v (p x),0),⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩,
      (t : ℝ),1-(t : ℝ),t.property.1,sub_nonneg.mpr t.property.2,by ring,?_⟩))
    ext <;> simp [a]
  let l : C(I × A,Z) :=
    ⟨fun w => ⟨⟨_,ray w.1 w.2⟩⟩,continuous_uliftUp.comp
      (Continuous.subtype_mk (by fun_prop) _)⟩
  let val : Z → E × ℝ := fun w => w.down.val
  have inj : Function.Injective val := fun _ _ e => ULift.ext (Subtype.ext e)
  let height := Prod.snd ∘ val
  have h₀ (x : A) : l (0,x) = base (p x) := by
    apply inj
    change ((1-(0 : ℝ)) • v (p x),(0 : ℝ)) = (v (p x),0)
    simp
  have h₁ (x : A) : l (1,x) = z := by
    apply inj
    change ((1-(1 : ℝ)) • v (p x),(1 : ℝ)) = (0,1)
    simp
  suffices h : Nonempty (ThomFamily.space p ≃ₜ Z) by
    exact fromPoly hP (X := TopCat.of (ThomFamily.space p))
      ((Classical.choice h).trans Homeomorph.ulift).toHomotopyEquiv
  apply Attachment.recognize p base z l h₀ h₁
  · exact fun _ _ e => hv (congrArg (Prod.fst ∘ val) e)
  · exact fun _ e => zero_ne_one (α := ℝ) (congrArg height e)
  · exact fun _ _ h k => ⟨fun e => k.ne (Subtype.ext (congrArg height e)),
      fun _ e => h.ne' (Subtype.ext (congrArg height e))⟩
  · intro t x s y _ ht _ _ e
    obtain rfl : t = s := Subtype.ext (congrArg height e)
    refine ⟨rfl,hi (hv ?_)⟩
    have hn : 1-(t : ℝ) ≠ 0 := sub_ne_zero.mpr (show (t : ℝ) < 1 from ht).ne'
    exact smul_right_injective E hn (congrArg (Prod.fst ∘ val) e)
  · intro w
    have hw : val w ∈ P := w.down.property
    rcases hw with ⟨_,⟨x,rfl⟩,he⟩|he|hr
    · exact Or.inr (Or.inl ⟨x,inj he⟩)
    · exact Or.inl (inj he)
    · obtain ⟨y,⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩,t,s,ht,hs,h,he⟩ := mem_iUnion₂.mp hr
      refine Or.inr (Or.inr ⟨⟨t,ht,by linarith⟩,x,inj ?_⟩)
      change ((1-t) • v (p x),t) = val w
      rw [← he,show 1-t = s by linarith]
      change (s • v (p x),t) = t • ((0,1) : E × ℝ) + s • (v (p x),(0 : ℝ))
      ext <;> simp


omit [CompactSpace X] [CompactSpace A] in
lemma modelOfEquiv {Y : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv X Y)
    (h : Model Y) : Model X := by
  obtain ⟨n,P,hp,⟨v⟩⟩ := h
  exact ⟨n,P,hp,⟨e.trans v⟩⟩

omit [CompactSpace X] in
theorem attachModel [FiniteDimensional ℝ E] [T2Space A] {P : Set E}
    (hp : Refinement.Poly P) (b : A ≃ₜ ↥P) (p : C(A,X)) (h : Model X) :
    Model (TopCat.of (ThomFamily.space p)) := by
  obtain ⟨n,L,⟨e⟩⟩ := triangulate h
  let f := (e.toFun.comp p).comp b.symm.toHomotopyEquiv.toFun
  obtain ⟨M,j,u,hM,hj,hx,_,_,ht⟩ := mappingCylinder hp L f
  let Y := TopCat.of (ULift.{u} ↥M)
  let a : Y ≃ₜ ↥M := Homeomorph.ulift
  let q : C(A,Y) := a.symm.toHomotopyEquiv.toFun.comp (j.comp b.toHomotopyEquiv.toFun)
  let v : C(Y,_) := ⟨fun y => (a y).val,continuous_subtype_val.comp a.continuous⟩
  have vi : Function.Injective v := fun _ _ eq => a.injective (Subtype.ext eq)
  have qi : Function.Injective q := by
    intro x y he
    have he' : j (b x) = j (b y) := a.symm.injective he
    exact b.injective (Subtype.ext (((hx _).1.symm.trans
      (congrArg (fun z : ↥M => z.val.1) he')).trans (hx _).1))
  have vm : range v = M := by
    ext x
    exact ⟨fun ⟨y,he⟩ => he ▸ (a y).property,
      fun h => ⟨a.symm ⟨x,h⟩,congrArg Subtype.val (a.apply_symm_apply _)⟩⟩
  have vj : v '' range q = Subtype.val '' range j := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨_,⟨b y,rfl⟩,congrArg Subtype.val (a.apply_symm_apply _).symm⟩
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      refine ⟨_,⟨b.symm y,rfl⟩,?_⟩
      change (a (a.symm (j (b (b.symm y))))).val = _
      rw [a.apply_symm_apply,b.apply_symm_apply]
  have : CompactSpace ↥M := isCompact_iff_compactSpace.mp hM.compact
  have cy : CompactSpace Y := by
    apply isCompact_univ_iff.mp
    rw [← Set.range_eq_univ.mpr a.symm.surjective]
    exact isCompact_range a.symm.continuous
  have my := embeddedCone q v qi vi (vm.symm ▸ hM) (vj.symm ▸ hj)
  let e' := (e.trans u.symm).trans a.symm.toHomotopyEquiv
  have h₁ : (u.toFun.comp (j.comp b.toHomotopyEquiv.toFun)).Homotopic (e.toFun.comp p) := by
    have hh := ht.comp (ContinuousMap.Homotopic.refl b.toHomotopyEquiv.toFun)
    have eq : f.comp b.toHomotopyEquiv.toFun = e.toFun.comp p := by
      exact ContinuousMap.ext fun x => congrArg (e.toFun.comp p) (b.symm_apply_apply x)
    rw [eq] at hh
    exact hh
  have h₂ : (u.invFun.comp (e.toFun.comp p)).Homotopic (j.comp b.toHomotopyEquiv.toFun) :=
    ((ContinuousMap.Homotopic.refl u.invFun).comp h₁.symm).trans
      (u.left_inv.comp (.refl _))
  have h₃ : (e'.toFun.comp p).Homotopic q :=
    (ContinuousMap.Homotopic.refl a.symm.toHomotopyEquiv.toFun).comp h₂
  obtain ⟨d⟩ := Attachment.invariance e' h₃
  exact modelOfEquiv (X := TopCat.of (ThomFamily.space p)) (Y := TopCat.of (ThomFamily.space q)) d my

end IndexGeometry.TOP08.ThomFamilies.Replacement

namespace IndexGeometry.TOP08.ThomFamilies.Replacement
open Set Classical P202.Cellular ThomFamily
variable {X : TopCat.{u}} [CWStructure X]

def Good (S : Set X) : Prop := IsCompact S ∧ Model (TopCat.of S)

omit [CWStructure X] in
lemma good_empty (X : TopCat.{u}) [T2Space X] : Good (X := X) ∅ := by
  have : IsEmpty (TopCat.of (↥(∅ : Set X))) := ⟨fun x => x.property⟩
  exact ⟨isCompact_empty,finiteModel _⟩

variable {n : ℕ} (i : Cell X n)

lemma open_closed : openCell X n i ⊆ closedCell X n i := by
  rintro _ ⟨x,rfl⟩
  exact ⟨interiorInclusion n x,rfl⟩

lemma cell_split (x : Disk n) :
    characteristic X n i x ∈ skeletonLT X n ∪ openCell X n i := by
  have hx : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  rcases hx.lt_or_eq with h|h
  · exact Or.inr ⟨⟨x.val,by simpa using h⟩,rfl⟩
  · exact Or.inl (CWStructure.boundary_lands n i
      (mem_univ (⟨x.val,by simpa using h⟩ : Sphere n)))

abbrev axis (n : ℕ) := TopCat.of (ULift.{u} (↥(Sphere n)))

lemma axis_norm (a : axis.{u} n) : ‖a.down.val‖ = 1 := by simp

def spokeVec (t : I) (a : axis.{u} n) := (1-(t : ℝ)) • a.down.val

lemma spoke_norm (t : I) (a : axis.{u} n) : ‖spokeVec t a‖ = 1-(t : ℝ) := by
  simp [spokeVec,norm_smul,abs_of_nonneg (sub_nonneg.mpr t.property.2)]

def radialDisk (t : I) (a : axis.{u} n) : Disk n :=
  ⟨spokeVec t a,by simp [spoke_norm,t.property.1]⟩

lemma radial_interior (t : I) (a : axis.{u} n) (ht : 0 < t) :
    (radialDisk t a).val ∈ OpenDisk n := by
  have h : (0 : ℝ) < t := ht
  simpa [radialDisk,spoke_norm] using h

lemma radial_surj (w : OpenDisk n) (hw : w.val ≠ 0) :
    ∃ (t : I) (a : axis.{u} n), radialDisk t a = interiorInclusion n w := by
  have h : ‖w.val‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using w.property
  have h' := norm_pos_iff.mpr hw
  let a : axis.{u} n := ⟨⟨‖w.val‖⁻¹ • w.val,by
    simp [norm_smul,inv_mul_cancel₀ h'.ne']⟩⟩
  refine ⟨⟨1-‖w.val‖,by constructor <;> linarith⟩,a,Subtype.ext ?_⟩
  change (1-(1-‖w.val‖)) • (‖w.val‖⁻¹ • w.val) = w.val
  rw [sub_sub_cancel,smul_smul,mul_inv_cancel₀ h'.ne',one_smul]

lemma injective_radial (t s : I) (a b : axis.{u} n) (ht : t < 1)
    (e : spokeVec t a = spokeVec s b) : t = s ∧ a = b := by
  have h := congrArg norm e
  rw [spoke_norm,spoke_norm] at h
  obtain rfl : t = s := Subtype.ext (by linarith)
  exact ⟨rfl,ULift.ext (Subtype.ext (smul_right_injective _
    (sub_ne_zero.mpr (show (t : ℝ) < 1 from ht).ne') e))⟩

lemma add_cell {S : Set X} (hs : Good (X := X) S) (hold : skeletonLT X n ⊆ S)
    (hd : ∀ x ∈ openCell X n i, x ∉ S) : Good (X := X) (S ∪ openCell X n i) := by
  let T := S ∪ openCell X n i
  have land (x : Disk n) : characteristic X n i x ∈ T :=
    (Set.union_subset_union hold (Set.Subset.refl _)) (cell_split i x)
  have : CompactSpace (↥S) := isCompact_iff_compactSpace.mp hs.1
  have cs : CompactSpace (↥(Sphere n)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace (axis.{u} n) := inferInstanceAs (CompactSpace (ULift.{u} ↥(Sphere n)))
  have : T2Space (axis.{u} n) := inferInstanceAs (T2Space (ULift.{u} ↥(Sphere n)))
  let p : C(axis.{u} n,TopCat.of S) :=
    ⟨fun a => ⟨boundaryMap X n i a.down,hold (CWStructure.boundary_lands n i (mem_univ _))⟩,
      ((characteristic X n i).continuous.comp
        ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)).subtype_mk _⟩
  let b : C(TopCat.of S,↥T) :=
    ⟨fun x => ⟨x.val,Or.inl x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let o : OpenDisk n := ⟨0,Metric.mem_ball_self one_pos⟩
  let z : ↥T := ⟨interiorMap X n i o,Or.inr ⟨o,rfl⟩⟩
  let l : C(I × axis.{u} n,↥T) :=
    ⟨fun w => ⟨characteristic X n i (radialDisk w.1 w.2),land _⟩,
      ((characteristic X n i).continuous.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))).subtype_mk _)).subtype_mk _⟩
  have h₀ (a : axis.{u} n) : l (0,a) = b (p a) := by
    apply Subtype.ext
    apply congrArg (characteristic X n i)
    change radialDisk 0 a = boundaryInclusion n a.down
    apply Subtype.ext
    simp [radialDisk,spokeVec,boundaryInclusion]
  have h₁ (a : axis.{u} n) : l (1,a) = z := by
    apply Subtype.ext
    apply congrArg (characteristic X n i)
    change radialDisk 1 a = interiorInclusion n o
    apply Subtype.ext
    simp [radialDisk,spokeVec,interiorInclusion,o]
  let interior (t : I) (a : axis.{u} n) (h : 0 < t) : OpenDisk n :=
    ⟨_,radial_interior t a h⟩
  have him : Function.Injective (interiorMap X n i) := (CWStructure.interior_embedding n i).injective
  have hl (t : I) (a : axis.{u} n) (ht : 0 < t) (ht' : t < 1) :
      l (t,a) ≠ z ∧ ∀ x, l (t,a) ≠ b x := by
    constructor
    · intro h
      have e : interior t a ht = o := him (congrArg Subtype.val h)
      have hzero : spokeVec t a = 0 := congrArg Subtype.val e
      have hn := spoke_norm t a
      rw [hzero,norm_zero] at hn
      exact (show (t : ℝ) < 1 from ht').ne (by linarith)
    · intro x h
      exact hd x.val ⟨interior t a ht,congrArg Subtype.val h⟩ x.property
  have hc (w : ↥T) : w = z ∨ (∃ x, b x = w) ∨ ∃ t a, l (t,a) = w := by
    rcases w.property with hw|⟨x,hx⟩
    · exact Or.inr (Or.inl ⟨⟨_,hw⟩,rfl⟩)
    by_cases h : x.val = 0
    · exact Or.inl (Subtype.ext (hx.symm.trans
        (congrArg (interiorMap X n i) (show x = o from Subtype.ext h))))
    obtain ⟨t,a,ha⟩ := radial_surj.{u} x h
    exact Or.inr (Or.inr ⟨t,a,Subtype.ext ((congrArg (characteristic X n i) ha).trans hx)⟩)
  obtain ⟨m⟩ := Attachment.recognize p b z l h₀ h₁
    (fun x y h => Subtype.ext (congrArg (fun w : ↥T => w.val) h))
    (fun x h => hd x.val ⟨o,(congrArg (fun w : ↥T => w.val) h).symm⟩ x.property)
    hl (fun t a s c ht ht' hs _ h => injective_radial t s a c ht'
      (congrArg Subtype.val (show interior t a ht = interior s c hs from
        him (congrArg Subtype.val h)))) hc
  constructor
  · have e : T = S ∪ closedCell X n i :=
      Set.Subset.antisymm (Set.union_subset_union (Set.Subset.refl _) (open_closed i))
        (union_subset subset_union_left (by rintro _ ⟨x,rfl⟩; exact land x))
    change IsCompact T
    rw [e]
    exact hs.1.union (isCompact_range (characteristic X n i).continuous)
  · obtain ⟨P,hp,⟨e⟩⟩ := sphereModel n
    exact modelOfEquiv (Y := TopCat.of (ThomFamily.space p)) m.symm.toHomotopyEquiv
      (attachModel hp (Homeomorph.ulift.trans e.symm) p hs.2)

variable [Finite (Σ m, Cell X m)]

lemma finiteStage (X : TopCat.{u}) [CWStructure X] [Finite (Σ m, Cell X m)] (n : ℕ) :
    Good (X := X) (skeletonLT X n) := by
  induction n with
  | zero =>
    rw [show skeletonLT X 0 = ∅ by simp [skeletonLT]]
    exact good_empty X
  | succ n ih =>
    have : Finite (Cell X n) := Finite.of_injective
      (fun c : Cell X n => (⟨n,c⟩ : Σ m, Cell X m)) (by intro i j e; simpa using e)
    have := Fintype.ofFinite (Cell X n)
    let S (t : Finset (Cell X n)) := skeletonLT X n ∪ ⋃ c ∈ t, openCell X n c
    have hs (t : Finset (Cell X n)) : Good (X := X) (S t) := by
      induction t using Finset.induction_on with
      | empty => simpa [S] using ih
      | @insert i t hi h =>
        have e : S (insert i t) = S t ∪ openCell X n i := by
          simp [S,union_assoc,union_comm (openCell X n i)]
        rw [e]
        apply add_cell i h subset_union_left
        intro x hx hmem
        have uniq (m : ℕ) (c : Cell X m) (h : x ∈ openCell X m c) :
            (⟨n,i⟩ : Σ d, Cell X d) = ⟨m,c⟩ :=
          CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x hx h
        rcases hmem with ho|ho
        · obtain ⟨m,hm,ho⟩ := mem_iUnion₂.mp ho
          obtain ⟨c,hc⟩ := mem_iUnion.mp ho
          exact hm.ne (congrArg Sigma.fst (uniq m c hc)).symm
        · obtain ⟨c,hc,hx'⟩ := mem_iUnion₂.mp ho
          have hci : i = c := by simpa using uniq n c hx'
          exact hi (hci.symm ▸ hc)
    have e : skeletonLT X (n+1) = S Finset.univ := by
      ext x
      constructor
      · intro hx
        obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp hx
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hl|he
        · exact Or.inl (mem_iUnion₂.mpr ⟨m,hl,hx⟩)
        · subst m
          obtain ⟨c,hc⟩ := mem_iUnion.mp hx
          exact Or.inr (mem_iUnion₂.mpr ⟨c,Finset.mem_univ _,hc⟩)
      · rintro (hx|hx)
        · obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨m,by omega,hx⟩
        · obtain ⟨c,_,hx⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨n,by omega,mem_iUnion.mpr ⟨c,hx⟩⟩
    rw [e]
    exact hs _

end IndexGeometry.TOP08.ThomFamilies.Replacement

namespace IndexGeometry.TOP08.ThomFamilies
open P202.Cellular Set

theorem replacement : ThomFamilySpec.replacement.{u} := by
  intro X hX
  obtain ⟨c,h⟩ := hX
  obtain ⟨n,hn⟩ := (Set.finite_range (fun i : Σ m, Cell X m => i.1)).bddAbove
  have e : skeletonLT X (n+1) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ m, ⋃ c : Cell X m, openCell X m c := by rw [CWStructure.cover]; trivial
    obtain ⟨m,i,hx⟩ := mem_iUnion₂.mp hx
    have hm : m ≤ n := hn ⟨⟨m,i⟩,rfl⟩
    exact mem_iUnion₂.mpr ⟨m,by omega,mem_iUnion.mpr ⟨i,hx⟩⟩
  have good := (Replacement.finiteStage X (n+1)).2
  rw [e] at good
  exact Replacement.triangulate
    (Replacement.modelOfEquiv (Y := TopCat.of (↥(univ : Set X)))
      (Homeomorph.Set.univ X).symm.toHomotopyEquiv good)

end IndexGeometry.TOP08.ThomFamilies

namespace IndexGeometry.TOP08.ThomFamilies.Change
open CategoryTheory HomologicalComplex ThomFamily P202Specs.RelativeSingularChains
set_option backward.isDefEq.respectTransparency false
variable {A X Y : TopCat.{u}} (p : C(A,X)) (f : C(Y,X)) (y : Y)

def back : Square (atPoint p (f y)) (atPoint (pull p f) y) :=
  ⟨⟨fun a => ⟨⟨(y,a.val),a.property.symm⟩,rfl⟩,
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _⟩,
    .id _,fun _ => rfl⟩

lemma retract : (back p f y).comp (OnFibre (comparison p f) y) =
    identity (atPoint (pull p f) y) := by
  have h : (back p f y).total.comp (OnFibre (comparison p f) y).total = .id _ := by
    apply ContinuousMap.ext
    intro a
    exact Subtype.ext (Subtype.ext (Prod.ext a.property.symm rfl))
  unfold Square.comp identity
  congr 1

lemma spherical {k : ℕ} (h : Spherical p k) : Spherical (pull p f) k := by
  constructor
  · exact ThomLocalComparison.pullFib h.1 f
  · intro x
    obtain ⟨e⟩ := h.2 (f x)
    let d : fibre (pull p f) x ≃ₜ fibre p (f x) :=
      ⟨⟨(OnFibre (comparison p f) x).total,(back p f x).total,
        fun a => Subtype.ext (Subtype.ext (Prod.ext a.property.symm rfl)),fun _ => rfl⟩,
        (OnFibre (comparison p f) x).total.continuous,(back p f x).total.continuous⟩
    exact ⟨d.toHomotopyEquiv.trans e⟩

lemma compose {B D W : TopCat.{u}} {a : C(A,X)} {b : C(B,Y)} {c : C(D,W)}
    (s : Square a b) (t : Square b c) (i : ℤ) :
    push (t.comp s).map i = push s.map i ≫ push t.map i :=
  ThomLocalComparison.compose functorial s t i

lemma unit (i : ℤ) : push (identity p).map i = 𝟙 _ := by
  rw [functorial.1]
  have h : OrdinarySpec.push (BasedMap.id (space p)) = 𝟙 _ :=
    (relativeFunctor OrdinarySpec.sing).map_id ⟨(space p).space,{(space p).point}⟩
  unfold push
  rw [h,homologyMap_id]

def fibreIso (i : ℤ) : R (space (atPoint (pull p f) y)) i ≅ R (space (atPoint p (f y))) i where
  hom := push (OnFibre (comparison p f) y).map i
  inv := push (back p f y).map i
  hom_inv_id := by rw [← compose,retract,unit]
  inv_hom_id := by
    rw [← compose]
    exact unit (atPoint p (f y)) i

variable {p} {k : ℕ}

def orientation (o : Orientation p k) : Orientation (pull p f) k where
  localIso x := fibreIso p f x k ≪≫ o.localIso (f x)
  invariant x z γ v L h₀ hL h₁ := by
    let b := back p f x
    let c := comparison p f
    let w := ((OnFibre c z).comp v).comp b
    let l : C(I × fibre p (f x),A) :=
      c.total.comp (L.comp ⟨fun a => (a.1,b.total a.2),
        continuous_fst.prodMk (b.total.continuous.comp continuous_snd)⟩)
    have e := o.invariant _ _ (γ.map f.continuous) w l
      (fun a => congrArg c.total (h₀ (b.total a)))
      (fun t a => (c.comm _).trans (congrArg f (hL t (b.total a))))
      (fun a => congrArg c.total (h₁ (b.total a)))
    apply (cancel_epi (fibreIso p f x k).inv).mp
    change push b.map k ≫ push v.map k ≫ push (OnFibre c z).map k ≫
      (o.localIso (f z)).hom = (fibreIso p f x k).inv ≫ (fibreIso p f x k).hom ≫ _
    rw [Iso.inv_hom_id_assoc,← Category.assoc,← Category.assoc]
    unfold w at e
    rw [compose,compose,← Category.assoc] at e
    exact e

lemma positiveComparison (o : Orientation p k) :
    Skeletal.Positive (orientation f o) o (comparison p f) := fun _ => rfl

lemma positiveTransport (o : Orientation p k) {g : C(Y,X)} (K : f.Homotopy g)
    (s : Square (pull p f) (pull p g)) (L : C(I × pullTotal p f,A))
    (hs : s.base = .id _) (h₀ : ∀ z, L (0,z) = z.val.2)
    (hL : ∀ i z, p (L (i,z)) = K (i,z.val.1))
    (h₁ : ∀ z, L (1,z) = (s.total z).val.2) :
    Skeletal.Positive (orientation f o) (orientation g o) s := by
  obtain ⟨t,b,h⟩ := s
  change b = _ at hs
  subst b
  intro x
  let a := back p f x
  let v := OnFibre (show Square (pull p f) (pull p g) from ⟨t,.id _,h⟩) x
  let c := OnFibre (comparison p g) x
  let w := (c.comp v).comp a
  let l : C(I × fibre p (f x),A) :=
    ⟨fun z => L (z.1,(a.total z.2).val),L.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp
        (a.total.continuous.comp continuous_snd)))⟩
  have e := o.invariant _ _ (K.evalAt x) w l
    (fun z => h₀ (a.total z).val) (fun i z => hL i (a.total z).val)
    (fun z => h₁ (a.total z).val)
  apply (cancel_epi (fibreIso p f x k).inv).mp
  change push a.map k ≫ push v.map k ≫ push c.map k ≫
    (o.localIso (g x)).hom = (fibreIso p f x k).inv ≫ (fibreIso p f x k).hom ≫ _
  rw [Iso.inv_hom_id_assoc,← Category.assoc,← Category.assoc]
  unfold w at e
  rw [compose,compose,← Category.assoc] at e
  exact e

lemma pushHomotopic {U V : BasedSpace.{u}} {a b : BasedMap U V}
    (h : a.hom.HomotopicRel b.hom {U.point}) (n : ℤ) : push a n = push b n :=
  ThomLocalComparison.pushHomotopic h n

lemma forwardHomotopic {a b : C(X,Y)} (h : a.Homotopic b) (n : ℤ) :
    forward a n = forward b n := by
  obtain ⟨H⟩ := h
  have e : TopCat.Homotopy (TopCat.ofHom a) (TopCat.ofHom b) := H
  obtain ⟨w⟩ := P202.PrismHomotopy.ordinary ℤ ℤ e
  exact w.symm.homologyMap_eq n

lemma baseIso (hp : Fibration p) (e : ContinuousMap.HomotopyEquiv Y X) (n : ℤ) :
    IsIso (push (comparison p e.toFun).map n) :=
  ThomLocalComparison.baseIso baseChange hp e n

open P202.Cellular

lemma extendNaturality {B : TopCat.{u}} {q : C(B,Y)}
    [CWStructure X] [CWStructure Y]
    (o : Orientation p k) (u : Orientation q k) (hq : Fibration q)
    (i : ℤ) (a : R (space p) (i+k) ⟶ H X i) (b : R (space q) (i+k) ⟶ H Y i)
    (hc : ∀ t : Square p q, Skeletal.Positive o u t →
      (∀ j : ℕ, Set.MapsTo t.base (skeleton X j) (skeleton Y j)) →
      push t.map (i+k) ≫ b = a ≫ forward t.base i)
    (s : Square p q) (hs : Skeletal.Positive o u s) :
    push s.map (i+k) ≫ b = a ≫ forward s.base i := by
  obtain ⟨t,ht,h,h',hm⟩ := Skeletal.cellular o u s hs hq
  rw [pushHomotopic h',forwardHomotopic h]
  exact hc t ht hm

end IndexGeometry.TOP08.ThomFamilies.Change

namespace IndexGeometry.TOP08.ThomFamilies
open CategoryTheory HomologicalComplex ThomFamily
open ThomAcyclicModels.Spec (S point)
open ThomOpenDescent (diagram diagramMap arrow changeBase)
open ThomLocalComparison (readout readIso readNat evaluate forgetPoint)

namespace Assembly
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)} {k : ℕ}

lemma forwardInverse (a : C(X,Y)) (b : C(Y,X))
    (h : (b.comp a).Homotopic (.id _)) (i : ℤ) :
    forward a i ≫ forward b i = 𝟙 _ := by
  unfold forward
  rw [← homologyMap_comp, ← Functor.map_comp]
  refine (Change.forwardHomotopic h i).trans ?_
  change homologyMap (OrdinarySpec.sing.map (𝟙 X)) i = _
  rw [OrdinarySpec.sing.map_id, homologyMap_id]

lemma singularQuasi (e : ContinuousMap.HomotopyEquiv X Y) :
    QuasiIso (OrdinarySpec.sing.map (TopCat.ofHom e.toFun)) := by
  rw [quasiIso_iff]
  intro i
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  exact ⟨⟨forward e.invFun i,forwardInverse _ _ e.left_inv i,forwardInverse _ _ e.right_inv i⟩⟩

/-- In the disk induction the comparison is evaluated on the pullback to
each domain over X. A homotopy inverse need not itself be a map over X. -/
theorem globalQuasi (F : S X ⟶ diagram p k)
    (hx : ∀ x : X, QuasiIso (F.app (point x)))
    (he : ∀ {U V : Over X} (g : U ⟶ V) (e : ContinuousMap.HomotopyEquiv U.left V.left),
      e.toFun = g.left.hom → QuasiIso ((diagram p k).map g))
    (hX : FiniteCW X) : QuasiIso (F.app (Over.mk (𝟙 X))) := by
  apply ThomDiskInduction.diskInduction_id X (fun U => QuasiIso (F.app U)) _ hX
  refine ⟨?_,?_,?_,?_⟩
  · intro Y hY h
    exact ThomOpenDescent.empty p k F (Over.mk h) hY
  · intro h
    have e : h = (point (h PUnit.unit)).hom := by
      apply ConcreteCategory.hom_ext
      rintro ⟨⟩
      rfl
    rw [e]
    exact hx _
  · intro Y Z h e hZ
    let g : Over.mk (TopCat.ofHom e.toFun ≫ h) ⟶ Over.mk h :=
      Over.homMk (TopCat.ofHom e.toFun) rfl
    have h₁ : QuasiIso ((S X).map g) := singularQuasi e
    have h₂ := he g e rfl
    apply (quasiIso_iff_comp_left ((S X).map g) (F.app (Over.mk h))).mp
    rw [F.naturality g]
    infer_instance
  · intro Y h U V hu hv hc
    exact ThomOpenDescent.glue p k F (Over.mk h) U V hu hv hc

/-- Apply the chain comparison and then return from the pullback cone to
the original one. At the identity this is the inverse Thom map. -/
def toCone (F : S X ⟶ diagram p k) (U : Over X) (i : ℤ) :
    H U.left i ⟶ R (space p) (i+k) :=
  homologyMap (F.app U) i ≫ readout (pull p U.hom.hom) k i (i+k) rfl ≫
    push (comparison p U.hom.hom).map (i+k)

lemma iso (hp : Fibration p) (F : S X ⟶ diagram p k)
    (h : QuasiIso (F.app (Over.mk (𝟙 X)))) (i : ℤ) :
    IsIso (toCone F (Over.mk (𝟙 X)) i) := by
  have := readIso quotientCone (pull p (Over.mk (𝟙 X)).hom.hom) k i (i+k) rfl
  have h' : IsIso (push (comparison p (Over.mk (𝟙 X)).hom.hom).map (i+k)) :=
    Change.baseIso hp (ContinuousMap.HomotopyEquiv.refl X) _
  unfold toCone
  infer_instance

lemma restrict (F : S X ⟶ diagram p k) (U : Over X) (i : ℤ) :
    forward U.hom.hom i ≫ toCone F (Over.mk (𝟙 X)) i = toCone F U i := by
  let V := Over.mk (𝟙 X)
  let g : U ⟶ V := Over.homMk U.hom (Category.comp_id _)
  have fac : (comparison p V.hom.hom).comp (arrow p g) = comparison p U.hom.hom := rfl
  have nat : forward U.hom.hom i ≫ homologyMap (F.app V) i =
      homologyMap (F.app U) i ≫ homologyMap ((diagram p k).map g) i := by
    exact (homologyMap_comp ((S X).map g) (F.app V) i).symm.trans
      ((congrArg (fun f => homologyMap f i) (F.naturality g)).trans (homologyMap_comp _ _ _))
  unfold toCone
  rw [← Category.assoc, nat, Category.assoc, ← Category.assoc (homologyMap ((diagram p k).map g) i)]
  erw [readNat (arrow p g) k i (i+k) rfl]
  rw [Category.assoc, ← Change.compose, fac]

lemma square (F : S X ⟶ diagram p k) (G : S Y ⟶ diagram q k)
    (s : Square p q) (U : Over X) (i : ℤ)
    (h : homologyMap (F.app U ≫ (diagramMap s k).app U) i =
      homologyMap (G.app ((Over.map (TopCat.ofHom s.base)).obj U)) i) :
    toCone F U i ≫ push s.map (i+k) =
      toCone G ((Over.map (TopCat.ofHom s.base)).obj U) i := by
  let V := (Over.map (TopCat.ofHom s.base)).obj U
  have fac : s.comp (comparison p U.hom.hom) =
      (comparison q V.hom.hom).comp (changeBase s U) := rfl
  unfold toCone
  rw [Category.assoc, Category.assoc, ← Change.compose, fac, Change.compose, ← h,
    homologyMap_comp, Category.assoc, ← Category.assoc (homologyMap ((diagramMap s k).app U) _)]
  erw [readNat (changeBase s U) k i (i+k) rfl]
  rw [Category.assoc]

lemma normalized (o : Orientation p k) (F : S X ⟶ diagram p k) (x : X)
    (hx : homologyMap (F.app (point x)) 0 ≫ evaluate p k x = (o.localIso x).inv) :
    push (includePoint p x).map (0 + (k : ℤ)) =
      eqToHom (congrArg (R (space (atPoint p x))) (zero_add (k : ℤ))) ≫
        (o.localIso x).hom ≫ forward (includePoint p x).base 0 ≫ toCone F (Over.mk (𝟙 X)) 0 := by
  have e : comparison p (point x).hom.hom = (includePoint p x).comp (forgetPoint p x) := rfl
  have h : toCone F (point x) 0 = (o.localIso x).inv ≫
      eqToHom (congrArg (R (space (atPoint p x))) (zero_add (k : ℤ)).symm) ≫
        push (includePoint p x).map (0 + (k : ℤ)) := by
    unfold toCone
    rw [e, Change.compose, ← hx]
    simp only [evaluate, readout, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  erw [restrict F (point x) 0, h, Iso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

end Assembly

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- Invert the comparison on the identity pullback. The same comparison on
a point and on the base map of a square gives the two compatibility laws. -/
theorem thom : ThomFamilySpec.thom.{u} := by
  intro k
  obtain ⟨F,hF,he,hn⟩ := ThomLocalComparison.comparison
    functorial homotopy transport baseChange quotientCone k
  let G (P : Oriented.{u} k) := F P.proj P.spherical P.orientation
  have good (P : Oriented.{u} k) : QuasiIso ((G P).app (Over.mk (𝟙 P.base))) :=
    Assembly.globalQuasi (G P) (fun x => (hF P.proj P.spherical P.orientation x).2)
      (he P.proj P.spherical) P.finite
  let T (P : Oriented.{u} k) (i : ℤ) : H P.base i ≅ R (space P.proj) (i+k) := by
    have := Assembly.iso P.spherical.1 (G P) (good P) i
    exact asIso (Assembly.toCone (G P) (Over.mk (𝟙 P.base)) i)
  refine ⟨fun P i => (T P i).symm,?_,?_⟩
  · intro P x
    apply (cancel_mono (T P 0).hom).mp
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Assembly.normalized P.orientation (G P) x (hF P.proj P.spherical P.orientation x).1
  · intro P Q s hs i
    have eq := Assembly.square (G P) (G Q) s (Over.mk (𝟙 P.base)) i
      (hn P.spherical Q.spherical P.orientation Q.orientation s hs _ _)
    have nat : (T P i).hom ≫ push s.map (i+k) = forward s.base i ≫ (T Q i).hom :=
      eq.trans (Assembly.restrict (G Q) (Over.mk (TopCat.ofHom s.base)) i).symm
    apply (cancel_epi (T P i).hom).mp
    apply (cancel_mono (T Q i).hom).mp
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
    exact nat

open ThomSuspensionSpec (System Models act orientedShift positive shift stage)

/-- The suspension isomorphisms work simultaneously for the section quotients,
the fibre inclusions and all positive squares. Each new interval is outermost.
For stable oriented collapses one may restrict to even k and even j. -/
theorem stabilized (k : ℕ) :
    ∃ (D : System.{u}) (T : ThomSuspensionSpec.Thom.{u} k),
      (∀ (P : Oriented.{u} k), ∃ m : Models P.proj, ∀ (j : ℕ) (i : ℤ),
        IsIso (push (m.map j) (i+k+j) ≫ (shift D P.proj (i+k) j).hom ≫ (T P i).hom)) ∧
      ∀ j : ℕ,
        let U := fun (P : Oriented.{u} k) (i : ℤ) => shift D P.proj (i+k) j ≪≫ T P i
        (∀ (P : Oriented.{u} k) (x : P.base),
          push (act (includePoint P.proj x) j) (0 + (k : ℤ) + j) ≫ (U P 0).hom =
            eqToHom (congrArg (R (stage (atPoint P.proj x) j))
              (show 0 + (k : ℤ) + j = k + (j : ℤ) by simp)) ≫
            (orientedShift D P x j).hom ≫ forward (includePoint P.proj x).base 0) ∧
        (∀ (P Q : Oriented.{u} k) (s : Square P.proj Q.proj), positive P Q s →
          (∀ x, push (act (OnFibre s x) j) ((k : ℤ)+j) ≫
            (orientedShift D Q (s.base x) j).hom = (orientedShift D P x j).hom) ∧
          ∀ i : ℤ, push (act s j) (i+k+j) ≫ (U Q i).hom = (U P i).hom ≫ forward s.base i) ∧
        ∀ (P : Oriented.{u} k) (x y : P.base)
          (v : Square (atPoint P.proj x) (atPoint P.proj y)),
          push v.map k ≫ (P.orientation.localIso y).hom = (P.orientation.localIso x).hom →
          push (act v j) ((k : ℤ)+j) ≫ (orientedShift D P y j).hom =
            (orientedShift D P x j).hom := by
  obtain ⟨D,_,hm⟩ := ThomSuspensionGroups.suspensionGroups.{u}
  obtain ⟨T,ht⟩ := ThomSuspensionGroups.stabilizedComparison thom D k
  refine ⟨D,T,?_,ht⟩
  intro P
  obtain ⟨m,h⟩ := hm quotientCone quotientSuspension P.proj
  refine ⟨m,fun j i => ?_⟩
  have := h j (i+k)
  rw [← Category.assoc]
  infer_instance

namespace Change
variable {A X Y : TopCat.{u}} {p : C(A,X)} {f g : C(Y,X)}

/-- A comparison and a choice of lift that induces it. -/
def Along (K : f.Homotopy g) (s : Square (pull p f) (pull p g)) : Prop :=
  s.base = .id _ ∧ ∃ L : C(I × pullTotal p f,A),
    (∀ z, L (0,z) = z.val.2) ∧ (∀ i z, p (L (i,z)) = K (i,z.val.1)) ∧
    (∀ z, L (1,z) = (s.total z).val.2)

/- A lift from a variable time back to zero compares the starts of any
two lifts agreeing at the end. At time zero this construction itself lifts
a constant path, so an additional vertical homotopy is included. -/
set_option maxHeartbeats 900000 in
private lemma starts (hp : Fibration p) (K : f.Homotopy g)
    (L M : C(I × pullTotal p f,A))
    (hL : ∀ i z, p (L (i,z)) = K (i,z.val.1))
    (hM : ∀ i z, p (M (i,z)) = K (i,z.val.1))
    (he : ∀ z, L (1,z) = M (1,z))
    (a b : C(pullTotal p f,pullTotal p f))
    (ha : ∀ z, (a z).val = (z.val.1,L (0,z)))
    (hb : ∀ z, (b z).val = (z.val.1,M (0,z))) :
    a.HomotopicWith b (fun w => ∀ z, (w z).val.1 = z.val.1) := by
  let W := pullTotal p f
  let Z := TopCat.of {z : I × W × A // p z.2.2 = K (z.1,z.2.1.val.1)}
  let path : C(I × Z,X) := ⟨fun z => K (min (unitInterval.symm z.1) z.2.val.1,z.2.val.2.1.val.1),
    K.continuous.comp (((unitInterval.continuous_symm.comp continuous_fst).min
      (continuous_subtype_val.comp continuous_snd).fst).prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd).snd.fst).fst)⟩
  obtain ⟨V,h₀,hV⟩ := hp Z path ⟨fun z => z.val.2.2,continuous_subtype_val.snd.snd⟩ (by
    intro z
    change _ = K (min (unitInterval.symm 0) z.val.1,_)
    rw [unitInterval.symm_zero,min_eq_right unitInterval.le_one']
    exact z.property)
  let back : C(Z,W) := ⟨fun z => ⟨(z.val.2.1.val.1,V (1,z)),by
    rw [hV]
    change _ = K (min (unitInterval.symm 1) z.val.1,_)
    rw [unitInterval.symm_one,min_eq_left unitInterval.nonneg']
    exact (K.map_zero_left _).symm⟩,
    by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_subtype_val.snd.fst).fst.prodMk
        (V.continuous.comp (continuous_const.prodMk continuous_id))⟩
  let last : C(W,Z) := ⟨fun z => ⟨(1,z,L (1,z)),hL 1 z⟩,
    (continuous_const.prodMk (continuous_id.prodMk
      (L.continuous.comp (continuous_const.prodMk continuous_id)))).subtype_mk _⟩
  have aux (N : C(I × W,A)) (n : C(W,W))
      (hN : ∀ i z, p (N (i,z)) = K (i,z.val.1))
      (hn : ∀ z, (n z).val = (z.val.1,N (0,z))) (h : ∀ z, L (1,z) = N (1,z)) :
      n.HomotopicWith (back.comp last) (fun w => ∀ z, (w z).val.1 = z.val.1) := by
    let l : C(I × W,Z) := ⟨fun z => ⟨(z.1,z.2,N z),hN z.1 z.2⟩,
      (continuous_fst.prodMk (continuous_snd.prodMk N.continuous)).subtype_mk _⟩
    let l₀ : C(W,Z) := ⟨fun z => l (0,z), l.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let v : C(I × W,W) := ⟨fun z => ⟨(z.2.val.1,V (z.1,l₀ z.2)),by
      rw [hV]
      change _ = K (min (unitInterval.symm z.1) 0,_)
      rw [min_eq_right unitInterval.nonneg']
      exact (K.map_zero_left _).symm⟩,
      by
        apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp continuous_snd).fst.prodMk (V.continuous.comp
          (continuous_fst.prodMk (l₀.continuous.comp continuous_snd)))⟩
    apply ContinuousMap.HomotopicWith.trans (g := back.comp l₀)
    · exact ⟨⟨⟨v,fun z => by
          apply Subtype.ext
          rw [hn]
          exact Prod.ext rfl (h₀ (l₀ z)),
          fun _ => rfl⟩,fun _ _ => rfl⟩⟩
    · exact ⟨⟨⟨back.comp l,fun _ => rfl,fun z => congrArg back
          (Subtype.ext (Prod.ext rfl (Prod.ext rfl (h z).symm)) : l (1,z) = last z)⟩,
          fun _ _ => rfl⟩⟩
  exact (aux L a hL ha (fun _ => rfl)).trans (aux M b hM hb he).symm

lemma roundTrip (hp : Fibration p) (K : f.Homotopy g)
    {s : Square (pull p f) (pull p g)} {t : Square (pull p g) (pull p f)}
    (hs : Along K s) (ht : Along K.symm t) :
    (t.total.comp s.total).HomotopicWith (.id _) (fun w => ∀ z, (w z).val.1 = z.val.1) := by
  obtain ⟨hs,L,h₀,hL,h₁⟩ := hs
  obtain ⟨ht,M,k₀,hM,k₁⟩ := ht
  have a (z : pullTotal p f) : (s.total z).val.1 = z.val.1 :=
    (s.comm z).trans (congrArg (fun u : C(Y,Y) => u z.val.1) hs)
  let N : C(I × pullTotal p f,A) := ⟨fun z => M (unitInterval.symm z.1,s.total z.2),
    M.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (s.total.continuous.comp continuous_snd))⟩
  refine starts hp K N L ?_ hL ?_ _ _ ?_ (fun z => Prod.ext rfl (h₀ z).symm)
  · intro i z
    refine (hM _ _).trans ?_
    change K (unitInterval.symm (unitInterval.symm i),(s.total z).val.1) = _
    rw [unitInterval.symm_symm,a]
  · intro z
    change M (unitInterval.symm 1,_) = _
    rw [unitInterval.symm_one,k₀,h₁]
  · intro z
    apply Prod.ext
    · exact (t.comm _).trans ((congrArg (fun u : C(Y,Y) => u (s.total z).val.1) ht).trans (a z))
    · change _ = M (unitInterval.symm 0,_)
      rw [unitInterval.symm_zero,k₁]
      rfl

lemma coneRoundTrip (hp : Fibration p) (K : f.Homotopy g)
    {s : Square (pull p f) (pull p g)} {t : Square (pull p g) (pull p f)}
    (hs : Along K s) (ht : Along K.symm t) :
    (t.map.hom.comp s.map.hom).HomotopicRel (.id _) {(space (pull p f)).point} := by
  obtain ⟨H⟩ := roundTrip hp K hs ht
  have e : (t.comp s).base = .id _ := by
    change t.base.comp s.base = _
    rw [ht.1,hs.1]
    rfl
  have h := homotopy (t.comp s) (identity (pull p f)) H.toHomotopy
    ((ContinuousMap.Homotopy.refl (.id Y)).cast e.symm rfl) (fun i z => H.prop i z)
  rw [functorial.1,functorial.2] at h
  exact h

/-- Reverse transport is inverse over Y up to vertical homotopy, and gives
a based homotopy inverse after passing to the Thom cones. -/
theorem transportInverse (hp : Fibration p) (K : f.Homotopy g)
    {s : Square (pull p f) (pull p g)} (hs : Along K s) :
    ∃ t : Square (pull p g) (pull p f), Along K.symm t ∧
      (t.total.comp s.total).HomotopicWith (.id _) (fun w => ∀ z, (w z).val.1 = z.val.1) ∧
      (s.total.comp t.total).HomotopicWith (.id _) (fun w => ∀ z, (w z).val.1 = z.val.1) ∧
      ThomFamily.Equivalence s.map := by
  obtain ⟨t,M,h,h₀,hM,h₁,_⟩ := transport p hp K.symm
  have ht : Along K.symm t := ⟨h,M,h₀,hM,h₁⟩
  have hs' : Along K.symm.symm s := by rw [ContinuousMap.Homotopy.symm_symm]; exact hs
  exact ⟨t,ht,roundTrip hp K hs ht,roundTrip hp K.symm ht hs',
    t.map,coneRoundTrip hp K hs ht,coneRoundTrip hp K.symm ht hs'⟩

end Change

/-- Pullback with the induced orientation on the actual strict fibres. -/
def reindex {Y : TopCat.{u}} {k : ℕ} (P : Oriented.{u} k) (hY : FiniteCW Y)
    (f : C(Y,P.base)) : Oriented.{u} k :=
  ⟨_,Y,pull P.proj f,hY,Change.spherical P.proj f P.spherical,Change.orientation f P.orientation⟩

/-- Naturality for pullback and for every transport supplied by a lift.
In the transport formula the homomorphism on the base is the identity. -/
theorem pullbackThom (k : ℕ) :
    ∃ T : ThomSuspensionSpec.Thom.{u} k, ∀ (P : Oriented.{u} k)
      (Y : TopCat.{u}) (hY : FiniteCW Y) (f : C(Y,P.base)),
      (∀ i : ℤ, push (comparison P.proj f).map (i+k) ≫ (T P i).hom =
        (T (reindex P hY f) i).hom ≫ forward f i) ∧
      ∀ (g : C(Y,P.base)) (K : f.Homotopy g) (s : Square (pull P.proj f) (pull P.proj g)),
        Change.Along K s → ∀ i : ℤ,
          push s.map (i+k) ≫ (T (reindex P hY g) i).hom = (T (reindex P hY f) i).hom := by
  obtain ⟨T,_,ht⟩ := thom.{u} k
  refine ⟨T,fun P Y hY f =>
    ⟨ht (reindex P hY f) P _ (Change.positiveComparison f P.orientation),?_⟩⟩
  rintro g K s ⟨hs,L,h₀,hL,h₁⟩ i
  have h := ht (reindex P hY f) (reindex P hY g) s
    (Change.positiveTransport f P.orientation K s L hs h₀ hL h₁) i
  refine h.trans ?_
  rw [hs]
  change _ ≫ homologyMap (OrdinarySpec.sing.map (𝟙 Y)) i = _
  rw [OrdinarySpec.sing.map_id,homologyMap_id]
  exact Category.comp_id _

namespace Radial
variable {X Y : TopCat.{u}} (V : PlaneBundle ℝ X) (g : V.Metric)
    (W : PlaneBundle ℝ Y) (h : W.Metric)

/-- A norm-preserving map over f acts on the sphere projections. -/
def onSphere (f : C(X,Y)) (F : C(V.Total,W.Total))
    (hn : ∀ a, Thom.normSq W h (F a) = Thom.normSq V g a)
    (hb : ∀ a, W.proj (F a) = f (V.proj a)) :
    Square (projection V g) (projection W h) :=
  ⟨Thom.sphereMap V g W h F hn,f,fun a => hb a.val.val⟩

variable [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]

lemma natural (f : C(X,Y)) (F : C(V.Total,W.Total))
    (hn : ∀ a, Thom.normSq W h (F a) = Thom.normSq V g a)
    (hb : ∀ a, W.proj (F a) = f (V.proj a))
    (hz : ∀ x, F (V.point x 0) = W.point (f x) 0)
    (hs : ∀ t a, F (scale V t a) = scale W t (F a)) :
    (Thom.map V g W h F hn).comp (forth V g) =
      (forth W h).comp (onSphere V g W h f F hn hb).map := by
  apply BasedMap.ext
  refine Cofiber.coneInd (plusMap (projection V g)) ?_ ?_
  · rintro (x|x)
    · exact congrArg (Thom.mk W h) (Subtype.ext (hz x))
    · rfl
  · rintro t (a|a)
    · exact congrArg (Thom.mk W h) (Subtype.ext (hs t a.val.val))
    · rfl

theorem isometry {f : C(X,Y)} (A : V.MapOver W f)
    (e : ∀ x v, W.inner h (f x) (A.linear x v) (A.linear x v) = V.inner g x v v) :
    ∃ s : Square (projection V g) (projection W h), s.base = f ∧
      (∀ a, (s.total a).val.val = W.point (f (V.proj a.val.val))
        (A.linear (V.proj a.val.val) (V.vector a.val.val))) ∧
      (Thom.isometryMap V g W h A e).comp (forth V g) = (forth W h).comp s.map := by
  let F : C(V.Total,W.Total) :=
    ⟨fun a => W.point (f (V.proj a)) (A.linear (V.proj a) (V.vector a)),A.continuous⟩
  have hn : ∀ a, Thom.normSq W h (F a) = Thom.normSq V g a := by
    rintro ⟨n,⟨⟨x,hx⟩,v⟩⟩
    subst n
    exact congrArg RCLike.re (e x v)
  refine ⟨onSphere V g W h f F hn (fun _ => rfl),rfl,fun _ => rfl,?_⟩
  apply natural V g W h f F hn (fun _ => rfl)
  · intro x
    exact congrArg (W.point (f x)) (map_zero (A.linear x))
  · rintro t ⟨n,⟨⟨x,hx⟩,v⟩⟩
    subst n
    exact congrArg (W.point (f x)) (map_smul (A.linear x) t v)

theorem pullback (f : C(Y,X)) :
    (Thom.pullbackMap V g f).comp (forth (V.pullback f) (Thom.pullbackMetric V g f)) =
      (forth V g).comp (onSphere (V.pullback f) (Thom.pullbackMetric V g f) V g f
        (Thom.pullbackTotal V f) (fun _ => rfl) (fun _ => rfl)).map :=
  natural _ _ _ _ f (Thom.pullbackTotal V f) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

end Radial

end IndexGeometry.TOP08.ThomFamilies
