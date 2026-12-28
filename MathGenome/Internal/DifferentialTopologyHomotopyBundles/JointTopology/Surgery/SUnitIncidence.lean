import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SUnitUpperGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SUnitIncomingCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SUnitAngularOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SUnitCoverData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1
import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceAtlas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_6
import Mathlib.Tactic.FieldSimp
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDeckAction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SUnitIncidence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace JointTopology.UnitIncidence
open Incidence Homotopy.HCover.Spec P202Specs.Topology.SubgroupCover
open CategoryTheory HomologicalComplex Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation LocalDegree ChartSignSpec
open P202Specs.RelativeFundamentalClass.Triple

/-- A connected arc deformed into the belt, fixing the intersections,
selects one translate of an arbitrary lifted lower block. -/
lemma commonTranslate {B D X Y : Type} [TopologicalSpace B] [TopologicalSpace D]
    [TopologicalSpace X] [ConnectedSpace X] [TopologicalSpace Y]
    {p : D → B} (hp : regularCover p) (l : C(Y,D)) (a : C(X,D))
    (b : C(X,Y)) (F : C(X × unitInterval,B))
    (start : ∀ x, p (a x) = F (x,0)) (finish : ∀ x, p (l (b x)) = F (x,1)) :
    ∃ g : deckGroup p, ∀ x, (∀ t, F (x,t) = F (x,0)) → a x = g.val (l (b x)) := by
  obtain ⟨H,⟨proj,h0⟩,_⟩ := Homotopy.HCover.homotopyLifting D B X p hp.1 F a start
  have cov := P202.Topology.covering_to_library hp.1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨g,hg⟩ := hp.2 _ _ ((finish x₀).trans (proj (x₀,1)).symm)
  have last : (fun x => g.val (l (b x))) = fun x => H (x,1) :=
    cov.eq_of_comp_eq (g.val.continuous.comp (l.continuous.comp b.continuous))
      (H.continuous.comp (continuous_id.prodMk continuous_const))
      (funext fun x => (g.property _).trans ((finish x).trans (proj (x,1)).symm)) x₀ hg
  refine ⟨g,fun x fixed => ?_⟩
  have path : (fun t => H (x,t)) = fun _ => a x :=
    cov.eq_of_comp_eq (H.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const (funext fun t => (proj (x,t)).trans ((fixed t).trans (start x).symm))
      0 (h0 x)
  exact (congrFun path 1).symm.trans (congrFun last x).symm

/-- The marked presentation together with the common sheet and the local
signs for any collar slide and any choices made by the incidence formula. -/
def geometry : Prop :=
  ∃ (L M : Closed.{0} 2) (C : Cobordism L M) (T : TwoLayer C 1),
    ConnectedSpace C.W.X ∧
    let k := 1
    let d := 2
    ∃ (base : C.W.X),
    let D := Total base
    let p : D → C.W.X := endpoint ⊥
    regularCover p ∧ ConnectedSpace D ∧
    let q := d+1-k
    let j := T.upper.old ∘ T.lower.afterStrip
    let V := range T.upper.old
    let A := j '' range T.lower.beforeStrip
    let Q := liftedPair p V A
    let I := {m // m ∈ T.lower.marks}
    let S := liftedSequence p (range id) (show A ⊆ V from by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨_,rfl⟩)
    ∃ (i : I) (m : {m // m ∈ blocks T.upper}),
    T.lower.marks = [i.val] ∧ blocks T.upper = [m.val] ∧
    let a := fun x : Surface 1 => m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)
    let P := {x | T.lower.outgoing.map (a x) ∈ i.val.2 '' belt k q}
    ∃ (order : Fin 3 ≃ P) (f : Surface k → E k),
      (∀ x r, T.lower.outgoing.map (a x) = i.val.2 r → f x = r.1.val) ∧
      ∃ α : ∀ x : P, Chart k x.val, (∀ x : P, BeltCount.transverse (α x) f) ∧
      (∀ x : P, let γ := fun v : E 1 => ((α x).e v).val.val
                ContDiffAt ℝ (⊤ : ℕ∞) γ 0 ∧ Function.Injective (fderiv ℝ γ 0)) ∧
    ∃ (h : DegreewiseShortExact S),
    ∃ l : I → Handle k q → D, (∀ i, Continuous (l i) ∧ p ∘ l i = j ∘ i.val.2) ∧
    ∃ o : I → H (punctured k) k, (∀ i, IsGenerator ℤ (o i)) ∧
      ∃ (u : diskPair (k+1) ⟶ liftedPair p (range id) V)
        (w : H (diskPair (k+1)) (↑(k+1 : ℕ))), IsGenerator ℤ w ∧
      (∀ x, p (u.map x).val = m.val.2 (axis 2 1 (OneLayer.coord 2 x))) ∧
      (∀ (K : unitInterval × fullLift p V → fullLift p V),
      CoreData.Strong {y | p y.val ∈ range j} K →
      (∀ x : Surface k, ∀ t : unitInterval,
        p (K (t,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val =
          T.upper.old (Cocore.level T.lower.extension (a x) (unitInterval.symm t))) →
      let y := fun x : Surface k => (K (1,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val
        ∀ x : P, y x.val ∈ l i '' belt k q) ∧
      ∀ e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))),
      let v := absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w)
      ∀ (x : P) (s t : ℤˣ) (R : E k ≃L[ℝ] E k),
        Signed ℤ (BeltCount.standard k) t (o i) →
        Signed ℤ (α x) s (restrictPoint ℤ (mem_univ x.val) k v) →
        Germ (f ∘ (α x).e) R →
        s.val * t.val * LinearSignSpec.sign R = if order.symm x = 1 then -1 else 1

/-- Read the coefficient of each deck element in the lifted connecting map.
Only the identity has any crossings, with contributions +1, −1 and +1. -/
theorem ofGeometry (hg : geometry) : JointTopology.UnitIncidence.statement := by
  classical
  obtain ⟨L,M,C,T,conn,base,hp,hD,i,m,lo,up,order,f,hf,α,hα,regular,h,l,hl,o,ho,u,w,hw,hu,
    sheet,signs⟩ := hg
  let := hD
  obtain ⟨z,c,hz,hc,modl,act,b,hb,read⟩ :=
    matrixEntries T le_rfl hp h l hl o ho
  let := modl
  refine ⟨L,M,C,T,conn,base,hp,hD,i,m,lo,up,order,f,hf,α,hα,regular,h,l,hl,o,ho,u,w,hw,hu,
    z,c,hz,hc,modl,act,b,hb,?_⟩
  let a := fun x : Surface 1 => m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)
  obtain ⟨e,K,hK,slide,_,count⟩ := read u w hw a (upperBoundary T m u hu)
  obtain ⟨_,uniq,formula⟩ := (count i).2 f hf α hα
  have same := sheet K hK slide
  ext g
  obtain ⟨fin,s,t,R,ht,inc,hs,eq⟩ := formula g
  let := fin.fintype
  rw [eq]
  by_cases hg : g = 1
  · subst g
    rw [MonoidAlgebra.coeff_one_one]
    let E' : Fin 3 ≃ ↥(Set.ofPred fun x : Surface 1 =>
        (K (1,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val ∈ l i '' belt 1 2) :=
      order.trans (Equiv.subtypeEquivRight (fun x => ⟨fun hx => same ⟨x,hx⟩, fun hx => inc hx⟩))
    let : Fintype (↥(Set.ofPred fun x : Surface 1 =>
        (K (1,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val ∈ l i '' belt 1 2)) := fin.fintype
    refine (Equiv.sum_comp E' (fun x => (s x).val * t.val * LinearSignSpec.sign (R x))).symm.trans ?_
    have val (r : Fin 3) : (s (E' r)).val * t.val * LinearSignSpec.sign (R (E' r)) =
        if r = 1 then -1 else 1 := by
      have hh := signs e (order r) (s (E' r)) t (R (E' r)) ht
        (hs (E' r)).1 (hs (E' r)).2
      rwa [Equiv.symm_apply_apply] at hh
    rw [Finset.sum_congr rfl (fun r _ => val r)]
    norm_num [Fin.sum_univ_succ]
  · have empty : IsEmpty (↥(Set.ofPred fun x : Surface 1 =>
        (K (1,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val ∈ (g.val ∘ l i) '' belt 1 2)) :=
      ⟨fun x => hg ((uniq ⟨x.val,inc x.property⟩).unique x.property (same ⟨x.val,inc x.property⟩))⟩
    rw [Fintype.sum_empty]
    simp [MonoidAlgebra.one_def, hg]

end JointTopology.UnitIncidence
namespace JointTopology.UnitIncidence
open Real
noncomputable section

def slope (x y : ℝ) := y * (1 - 2*x) / x

lemma slope_derivative (t : ℝ) (h : 0 < cos t) :
    HasDerivAt (fun s => slope (cos s) (sin s))
      ((cos t * (1-2*cos t) + 2*sin t^2) / cos t +
        sin t * (1-2*cos t) * sin t / cos t^2) t := by
  unfold slope
  convert ((hasDerivAt_sin t).mul (((hasDerivAt_cos t).const_mul 2).const_sub 1)).div
    (hasDerivAt_cos t) h.ne' using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

lemma crossings (x y : ℝ) (h : x^2 + y^2 = 1) :
    (0 < x ∧ slope x y = 0) ↔
    (x = 1 ∧ y = 0) ∨ (x = 1/2 ∧ y = √3/2) ∨ (x = 1/2 ∧ y = -(√3/2)) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · rintro ⟨hx,hy⟩
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right hx.ne') with r|r
    · left
      exact ⟨by nlinarith, r⟩
    · have e : x = 1/2 := by linarith
      rw [e] at h
      have p : (y - √3/2)*(y + √3/2) = 0 := by nlinarith
      rcases mul_eq_zero.mp p with a|a
      · exact .inr (.inl ⟨e,by linarith⟩)
      · exact .inr (.inr ⟨e,by linarith⟩)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num [slope]

lemma derivative_at_crossing (x y : ℝ) (h : x^2 + y^2 = 1)
    (hx : 0 < x) (hy : slope x y = 0) :
    (x * (1-2*x) + 2*y^2) / x + y * (1-2*x) * y / x^2 =
      if x = 1 then -1 else 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rcases (crossings x y h).mp ⟨hx,hy⟩ with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    norm_num [div_pow,hs]

end
end JointTopology.UnitIncidence

namespace JointTopology.UnitIncidence
open HandleData Set Surgery.SDeckAction.Spec

/-- The whole short arc fits into the product annulus, since on the
right half-plane the normalization of (x,y(1-2x)) is R(slope x y). -/
lemma slope_bound (x y : ℝ) (h : x^2 + y^2 = 1) (hx : 1/2 ≤ x) :
    |slope x y| ≤ 1 := by
  have xp : 0 < x := by linarith
  have yl : |y| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [slope,abs_div,abs_of_pos xp,div_le_iff₀ xp,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) yl).trans (by
    rw [abs_of_nonpos (show 1 - 2*x ≤ 0 by linarith)]
    nlinarith [sq_nonneg y])

/-- Given an arc in the block, choose one translate of a handle lift
that works for *every* lift of the prescribed collar slide starting at
the given upper core. The arc need not be embedded. -/
lemma arcLift {B D X : Type} [TopologicalSpace B] [TopologicalSpace D]
    [TopologicalSpace X] [ConnectedSpace X] {p : D → B} (hp : regularCover p)
    (l : C(Handle 1 2,D)) (b : C(X,Handle 1 2)) (a : C(X,D))
    (slide : C(X × unitInterval,B))
    (start : ∀ x, p (a x) = slide (x,0)) (finish : ∀ x, p (l (b x)) = slide (x,1)) :
    ∃ l' : C(Handle 1 2,D), p ∘ l' = p ∘ l ∧
      ∀ H : C(X × unitInterval,D), (∀ x, H (x,0) = a x) →
        (∀ z, p (H z) = slide z) →
        ∀ x, b x ∈ belt 1 2 → H (x,1) ∈ l' '' belt 1 2 := by
  obtain ⟨H,⟨proj,h0⟩,unique⟩ :=
    Homotopy.HCover.homotopyLifting D B X p hp.1 slide a start
  have cov := P202.Topology.covering_to_library hp.1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨g,hg⟩ := hp.2 _ _ ((finish x₀).trans (proj (x₀,1)).symm)
  let l' : C(Handle 1 2,D) := ⟨g.val ∘ l, g.val.continuous.comp l.continuous⟩
  have last : (fun x => l' (b x)) = fun x => H (x,1) :=
    cov.eq_of_comp_eq (l'.continuous.comp b.continuous)
      (H.continuous.comp (continuous_id.prodMk continuous_const))
      (funext fun x => (g.property _).trans ((finish x).trans (proj (x,1)).symm)) x₀ hg
  refine ⟨l',funext (fun z => g.property (l z)),?_⟩
  intro J hj pj x hx
  rw [unique J ⟨pj,hj⟩]
  exact ⟨b x,hx,congrFun last x⟩

end JointTopology.UnitIncidence

namespace JointTopology.UnitIncidence
open HandleData SurgeryData Surgery.Radial Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
open Set Topology
abbrev Torus := Rim 2 2

/-- An unnormalized direction, allowed to depend smoothly on the longitude. -/
structure Direction where
  a : V 2 → ℝ
  b : V 2 → ℝ
  ca : ContDiff ℝ ∞ a
  cb : ContDiff ℝ ∞ b
  nonzero : ∀ z : Sphere 2, a z.val ≠ 0 ∨ b z.val ≠ 0

def meridian : Direction :=
  ⟨fun _ => 1, fun _ => 0, contDiff_const, contDiff_const, fun _ => .inl one_ne_zero⟩

def twisted : Direction where
  a z := z 0
  b z := z 1 * (1 - 2*z 0)
  ca := contDiff_euclidean.mp contDiff_id 0
  cb := (contDiff_euclidean.mp contDiff_id 1).mul
    (contDiff_const.sub (contDiff_const.mul (contDiff_euclidean.mp contDiff_id 0)))
  nonzero z := by
    by_contra! h
    have hz : z.val = 0 := by
      ext i
      fin_cases i
      · exact h.1
      · simpa [h.1] using h.2
    simpa [hz] using z.property

namespace Direction
variable (d : Direction)

def raw (p : V 2 × V 1) : V 2 :=
  !₂[d.a p.1 - p.2 0 * d.b p.1, d.b p.1 + p.2 0 * d.a p.1]

def dot (p : V 2 × V 2) := d.a p.2 * p.1 0 + d.b p.2 * p.1 1
def cross (p : V 2 × V 2) := d.a p.2 * p.1 1 - d.b p.2 * p.1 0

lemma smoothRaw : ContDiff ℝ ∞ d.raw := by
  have a := d.ca.comp (contDiff_fst (F := V 1))
  have b := d.cb.comp (contDiff_fst (F := V 1))
  have c : ContDiff ℝ ∞ (fun p : V 2 × V 1 => p.2 0) :=
    contDiff_euclidean.mp contDiff_snd 0
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact a.sub (c.mul b)
  · exact b.add (c.mul a)

lemma smoothDot : ContDiff ℝ ∞ d.dot :=
  ((d.ca.comp contDiff_snd).mul (contDiff_euclidean.mp contDiff_fst 0)).add
    ((d.cb.comp contDiff_snd).mul (contDiff_euclidean.mp contDiff_fst 1))

lemma smoothCross : ContDiff ℝ ∞ d.cross :=
  ((d.ca.comp contDiff_snd).mul (contDiff_euclidean.mp contDiff_fst 1)).sub
    ((d.cb.comp contDiff_snd).mul (contDiff_euclidean.mp contDiff_fst 0))

lemma dot_raw (z : Sphere 2) (s : V 1) :
    0 < d.dot (d.raw (z.val,s),z.val) := by
  change 0 < d.a z.val * (d.a z.val - s 0 * d.b z.val) +
    d.b z.val * (d.b z.val + s 0 * d.a z.val)
  rcases d.nonzero z with h|h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (d.b z.val)]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (d.a z.val)]

lemma raw_ne (z : Sphere 2) (s : V 1) : d.raw (z.val,s) ≠ 0 := by
  intro e
  have h := d.dot_raw z s
  rw [e] at h
  simp [dot] at h

def annulus (p : Wall 2 1) : Torus :=
  (⟨normalizeV (d.raw (p.1.val,p.2.val)), normalizeV_norm (d.raw_ne _ _)⟩,p.1)

def coords (z : Torus) := (z.1.val,z.2.val)

lemma dot_pos (p : Wall 2 1) : 0 < d.dot (coords (d.annulus p)) := by
  have h := mul_pos (inv_pos.mpr (norm_pos_iff.mpr (d.raw_ne p.1 p.2.val)))
    (d.dot_raw p.1 p.2.val)
  simp only [coords,annulus,normalizeV,dot,PiLp.smul_apply,smul_eq_mul] at *
  linarith

lemma read_s (p : Wall 2 1) :
    d.cross (coords (d.annulus p)) / d.dot (coords (d.annulus p)) = p.2.val 0 := by
  apply (div_eq_iff (d.dot_pos p).ne').mpr
  simp only [coords,annulus,normalizeV,dot,cross,PiLp.smul_apply,smul_eq_mul]
  generalize ‖d.raw (p.1.val,p.2.val)‖⁻¹ = r
  simp [raw]
  ring

lemma inj : Function.Injective d.annulus := by
  intro p q e
  refine Prod.ext (congrArg Prod.snd e) (Subtype.ext ?_)
  ext i
  rw [Subsingleton.elim i 0, ← d.read_s p, ← d.read_s q, e]

lemma embedding : IsEmbedding d.annulus := by
  let : CompactSpace (Sphere 2) := isCompact_iff_compactSpace.mp (by
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1)
  let : CompactSpace (Disk 1) := isCompact_iff_compactSpace.mp (by
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 1) 1)
  have c : Continuous (fun p : Wall 2 1 => d.raw (p.1.val,p.2.val)) :=
    d.smoothRaw.continuous.comp (by fun_prop)
  refine (Continuous.isClosedEmbedding ?_ d.inj).isEmbedding
  exact (((c.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (d.raw_ne p.1 p.2.val))).smul c).subtype_mk
    (fun p => normalizeV_norm (d.raw_ne p.1 p.2.val))).prodMk continuous_fst

end Direction

def footZero (z : Sphere 2) : Wall 2 1 := (z,⟨0,by simp⟩)

lemma twisted_direction (z : Sphere 2) :
    twisted.raw (z.val,0) = !₂[z.val 0,z.val 1 * (1-2*z.val 0)] := by
  simp [Direction.raw,twisted]

lemma meridian_direction (z : Sphere 2) (s : V 1) :
    meridian.raw (z.val,s) = !₂[1,s 0] := by
  simp [Direction.raw,meridian]

lemma unit_eq (z : Sphere 2) : z.val 0 ^ 2 + z.val 1 ^ 2 = 1 := by
  have e := EuclideanSpace.real_norm_sq_eq z.val
  rw [Fin.sum_univ_two,z.property,one_pow] at e
  exact e.symm

lemma in_annulus (z : Sphere 2) (s : Disk 1) :
    twisted.annulus (footZero z) = meridian.annulus (z,s) ↔
      0 < z.val 0 ∧ z.val 1 * (1-2*z.val 0) / z.val 0 = s.val 0 := by
  constructor
  · intro h
    have hp := meridian.dot_pos (z,s)
    have hr := meridian.read_s (z,s)
    rw [← h] at hp hr
    let r := ‖twisted.raw (z.val,0)‖⁻¹
    have rp : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (twisted.raw_ne z 0))
    change 0 < 1 * (r * twisted.raw (z.val,0) 0) + 0 * _ at hp
    simp only [twisted_direction, one_mul,zero_mul,add_zero] at hp
    refine ⟨pos_of_mul_pos_right hp rp.le,?_⟩
    simp only [Direction.cross,Direction.dot,Direction.coords,Direction.annulus,
      footZero,normalizeV,PiLp.smul_apply,smul_eq_mul,meridian,one_mul,zero_mul,sub_zero,
      add_zero] at hr
    rw [mul_div_mul_left _ _ rp.ne',twisted_direction] at hr
    exact hr
  · rintro ⟨hx,h⟩
    have e : twisted.raw (z.val,0) = z.val 0 • meridian.raw (z.val,s.val) := by
      rw [twisted_direction,meridian_direction]
      ext i
      fin_cases i
      · exact (mul_one _).symm
      · exact ((div_eq_iff hx.ne').mp h).trans (mul_comm _ _)
    refine Prod.ext (Subtype.ext ?_) rfl
    change normalizeV (twisted.raw (z.val,0)) = normalizeV (meridian.raw (z.val,s.val))
    rw [e,normalizeV,normalizeV,norm_smul,Real.norm_eq_abs,abs_of_pos hx,
      mul_inv_rev, mul_smul, inv_smul_smul₀ hx.ne']

open Real
def hits := {z : Sphere 2 | twisted.annulus (footZero z) = meridian.annulus (footZero z)}

lemma hits_iff (z : Sphere 2) :
    z ∈ hits ↔ (z.val 0 = 1 ∧ z.val 1 = 0) ∨
      (z.val 0 = 1/2 ∧ z.val 1 = √3/2) ∨ (z.val 0 = 1/2 ∧ z.val 1 = -(√3/2)) :=
  (in_annulus z ⟨0,by simp⟩).trans (crossings _ _ (unit_eq z))

def rootVec : Fin 3 → V 2 :=
  ![!₂[1/2, -(√3/2)],!₂[1,0],!₂[1/2,√3/2]]

lemma root_unit (i : Fin 3) : ‖rootVec i‖ = 1 := by
  have h : ‖rootVec i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    fin_cases i <;> norm_num [rootVec,div_pow, Real.sq_sqrt]
  nlinarith [norm_nonneg (rootVec i)]

def root (i : Fin 3) : hits :=
  ⟨⟨rootVec i,root_unit i⟩, by
    apply (hits_iff _).mpr
    fin_cases i <;> simp [rootVec]⟩

lemma root_bijective : Function.Bijective root := by
  constructor
  · intro i j h
    have e : rootVec i 1 = rootVec j 1 :=
      congrArg (fun z : hits => z.val.val 1) h
    have pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    fin_cases i <;> fin_cases j <;> first | rfl | simp [rootVec] at e
    all_goals linarith
  · intro z
    rcases (hits_iff z.val).mp z.property with (⟨h,k⟩|⟨h,k⟩|⟨h,k⟩)
    · refine ⟨1,Subtype.ext (Subtype.ext ?_)⟩
      ext i
      fin_cases i <;> [exact h.symm; exact k.symm]
    · refine ⟨2,Subtype.ext (Subtype.ext ?_)⟩
      ext i
      fin_cases i <;> [exact h.symm; exact k.symm]
    · refine ⟨0,Subtype.ext (Subtype.ext ?_)⟩
      ext i
      fin_cases i <;> [exact h.symm; exact k.symm]

def hitOrder : Fin 3 ≃ hits := Equiv.ofBijective root root_bijective

lemma middle_iff (z : hits) : hitOrder.symm z = 1 ↔ z.val.val 0 = 1 := by
  obtain ⟨i,rfl⟩ := hitOrder.surjective z
  rw [Equiv.symm_apply_apply]
  change i = 1 ↔ rootVec i 0 = 1
  fin_cases i <;> norm_num [rootVec]

def torusPlots : Plots Torus := ambient Direction.coords

theorem torusCover : TestedCover 2 torusPlots ∅ := by
  intro z
  obtain ⟨c,hc,tc⟩ := sphereCoord z.1
  obtain ⟨b,hb,tb⟩ := sphereCoord z.2
  refine interiorMarked (Q := torusPlots) (B := ∅) (d := 1) (z := z)
    (c.prod b) ⟨hc,hb⟩ (by simp [Module.finrank_prod]) ?_ (by simp)
  intro m s f x hx
  change Good x (fun y => ((f y).1.val,(f y).2.val)) ↔
    ContinuousAt f x ∧ Good x (fun y => (c (f y).1,b (f y).2))
  rw [goodPair,goodPair]
  have e (cf : ContinuousAt f x) := and_congr (tc (fun y => (f y).1) x cf.fst hx.1)
    (tb (fun y => (f y).2) x cf.snd hx.2)
  constructor
  · intro h
    have cf : ContinuousAt f x :=
      (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous h.1)).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous h.2))
    exact ⟨cf,(e cf).mp h⟩
  · exact fun h => (e h.1).mpr h.2

def torus : Closed.{0} 2 where
  X := Torus
  kind := .halfSpace
  smooth := torusCover.build.choose
  closed := by
    have : CompactSpace (Sphere 2) := isCompact_iff_compactSpace.mp (by
      simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1)
    exact ⟨inferInstance,torusCover.build.choose_spec.1⟩

lemma Direction.smooth (d : Direction) (z : Wall 2 1) :
    matchesAt (wallPlots 2 1) (charts torus.smooth) d.annulus z := by
  intro m s f x _
  refine Iff.trans ?_ (torusCover.build.choose_spec.2 s (d.annulus ∘ f) x).symm
  let w := fun y : s => ((f y).1.val,(f y).2.val)
  let v := fun y : s => coords (d.annulus (f y))
  change Good x w ↔ Good x v
  constructor
  · intro h
    exact germPair ((germMap h d.raw d.smoothRaw).normalized (d.raw_ne _ _)) (germFst h)
  · intro h
    have hr : Good x (fun y => d.cross (v y) / d.dot (v y)) :=
      ambient_comp (i := id) h (isOpen_lt continuous_const d.smoothDot.continuous)
        (d.dot_pos (f x)) (g := fun u => d.cross u / d.dot u)
        (d.smoothCross.contDiffOn.div d.smoothDot.contDiffOn (fun _ hu => ne_of_gt hu))
    let diag := fun t : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => t) : V 1)
    have hd : ContDiff ℝ ∞ diag := contDiff_euclidean.mpr (fun _ => contDiff_id)
    refine germPair (germSnd h) (germChange ?_ (germMap hr diag hd))
    apply Filter.Eventually.of_forall
    intro y
    ext i
    exact (d.read_s (f y)).trans (congrArg (fun j => (f y).2.val j) (Subsingleton.elim _ _))

def Direction.framing (d : Direction) : Framing torus 2 1 :=
  ⟨rfl,d.annulus,d.embedding,d.smooth⟩

end JointTopology.UnitIncidence

namespace JointTopology.UnitIncidence
open HandleData SurgeryData
section
variable {L : Closed.{0} 2} {W Y : Body.{0} 3}
  {F : Face W L} {G : Face Y torus} {a : Framing L 1 2}
  (S : Step F G a) (mark : S.endMap.insert = meridian.framing.a)

/-- Read the whole free face, including points in the seam. -/
lemma blockOnLevel (u : torus.X) (r : Handle 1 2) (h : G.map u = S.glue.block r) :
    ∃ p, u = S.endMap.insert p ∧ free p = r := by
  have inj : Function.Injective F.map := Subtype.val_injective.comp F.embedding.2.1
  obtain ⟨w,rfl⟩ := S.endMap.quotientMap.surjective u
  cases w with
  | inr p => exact ⟨p,rfl,S.glue.blockEmb.injective ((S.newEnd p).symm.trans h)⟩
  | inl x =>
    obtain ⟨z,hz,rfl⟩ := (S.glue.meet _ r).mp ((S.oldEnd x).symm.trans h)
    have hn : ¬ ‖z.2.val‖ < 1 := fun lt => x.property ⟨z,lt,inj hz⟩
    let v : Rim 1 2 := (z.1,⟨z.2.val,le_antisymm z.2.property (le_of_not_gt hn)⟩)
    exact ⟨rim v.swap,(S.endMap.meet x _).mpr ⟨v,(inj hz).symm,rfl⟩,rfl⟩

def projection (z : Sphere 2) : V 1 :=
  WithLp.toLp 2 (fun _ => slope (z.val 0) (z.val 1))

include mark in
lemma read_normal (z : Sphere 2) (r : Handle 1 2)
    (h : G.map (twisted.framing.a (footZero z)) = S.glue.block r) : projection z = r.1.val := by
  obtain ⟨⟨w,s⟩,e,rfl⟩ := blockOnLevel S _ _ h
  rw [mark] at e
  have eq : z = w := congrArg (fun p : Torus => p.2) e
  subst w
  ext i
  rw [Subsingleton.elim i 0]
  exact ((in_annulus z s).mp e).2

include mark in
lemma belt_iff (z : Sphere 2) :
    G.map (twisted.framing.a (footZero z)) ∈ S.glue.block '' belt 1 2 ↔ z ∈ hits := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨⟨w,s⟩,e,rfl⟩ := blockOnLevel S _ _ h.symm
    rw [mark] at e
    have eq : z = w := congrArg (fun p : Torus => p.2) e
    subst w
    have es : s = (⟨0,by simp⟩ : Disk 1) := Subtype.ext hr.1
    rw [es] at e
    exact e
  · intro h
    refine ⟨free (footZero z),⟨rfl,z.property⟩,?_⟩
    rw [← S.newEnd,mark]
    exact congrArg G.map (show meridian.framing.a (footZero z) =
      twisted.framing.a (footZero z) from Eq.symm h)

end
end JointTopology.UnitIncidence

namespace JointTopology.UnitIncidence
open HandleData SurgeryData Set

lemma circleConnected : ConnectedSpace (Sphere 2) := by
  apply isConnected_iff_connectedSpace.mp
  simpa [Metric.sphere] using! isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp : 1 < Module.finrank ℝ (V 2)))
    (0 : V 2) (show (0:ℝ) ≤ 1 by norm_num)

lemma torusConnected : ConnectedSpace torus.X := by
  have := circleConnected
  change ConnectedSpace (Sphere 2 × Sphere 2)
  infer_instance

lemma traceConnected {d : Direction} {M : Closed.{0} 2} {C : Cobordism torus M}
    (T : Trace d.framing C) : ConnectedSpace C.W.X := by
  have := torusConnected
  exact SUnitUpperGlue.attachedConnected _ T.step.glue.toPushout
    (T.product.2.connectedSpace T.product.1.1.continuous)

theorem forwardTrace (d : Direction) :
    ∃ (M : Closed.{0} 2) (C : Cobordism torus M), ConnectedSpace C.W.X ∧
      Nonempty (Trace d.framing C) := by
  obtain ⟨M,C,T,_⟩ := Surgery.trace d.framing
  exact ⟨M,C,traceConnected T,⟨T⟩⟩

end JointTopology.UnitIncidence

namespace JointTopology.UnitIncidence
open HandleData SurgeryData

/-- The lower cobordism with its entire inserted annulus parametrized. -/
theorem lowerTrace :
    ∃ (L : Closed.{0} 2) (C : Cobordism L torus), ConnectedSpace C.W.X ∧
      ∃ (a : Framing L 1 2) (T : Trace a C), T.step.endMap.insert = meridian.framing.a := by
  obtain ⟨L,C,h,⟨T⟩⟩ := forwardTrace meridian
  obtain ⟨U,hu⟩ := Surgery.dualTrace T
  exact ⟨L,DualData.turn C,h,_,U,hu.1⟩

end JointTopology.UnitIncidence

namespace JointTopology.UnitIncidence
open HandleData Real Set Topology
open scoped ContDiff

def point (t : ℝ) : Sphere 2 :=
  ⟨!₂[cos t,sin t],by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow]
    exact cos_sq_add_sin_sq t⟩

def phase (z : Sphere 2) := arctan (z.val 1 / z.val 0)

lemma point_phase (z : Sphere 2) (h : 0 < z.val 0) : point (phase z) = z := by
  have hq : √(1 + (z.val 1 / z.val 0)^2) = 1 / z.val 0 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith [unit_eq z]
  apply Subtype.ext
  ext i
  fin_cases i
  · change cos (arctan _) = _
    rw [cos_arctan,hq,one_div_one_div]
    rfl
  · change sin (arctan _) = _
    rw [sin_arctan,hq]
    field_simp
    rfl

lemma smoothPoint : ContDiff ℝ ∞ (fun t => (point t).val) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

def angleChart (t : ℝ) : OpenPartialHomeomorph (V 1) (Sphere 2) where
  toFun v := point (t + v 0)
  invFun z := WithLp.toLp 2 (fun _ => phase z - t)
  source := {v | t + v 0 ∈ Ioo (-(π/2)) (π/2)}
  target := {z | 0 < z.val 0}
  map_source' _ hv := cos_pos_of_mem_Ioo hv
  map_target' z _ := by
    change t + (phase z - t) ∈ Ioo (-(π/2)) (π/2)
    rw [add_sub_cancel]
    exact arctan_mem_Ioo _
  left_inv' v hv := by
    ext i
    change phase (point (t + v 0)) - t = v i
    have e : phase (point (t + v 0)) = t + v 0 := by
      change arctan (sin (t + v 0) / cos (t + v 0)) = _
      rw [← tan_eq_sin_div_cos,arctan_tan hv.1 hv.2]
    rw [e,add_sub_cancel_left,Subsingleton.elim i 0]
  right_inv' z hz := by
    change point (t + (phase z - t)) = z
    rw [add_sub_cancel,point_phase z hz]
  open_source := isOpen_Ioo.preimage (show Continuous (fun v : V 1 => t + v 0) by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := (IsInducing.subtypeVal.continuous_iff.mpr
    (smoothPoint.continuous.comp (show Continuous (fun v : V 1 => t + v 0) by fun_prop))).continuousOn
  continuousOn_invFun := by
    have c : Continuous (fun r : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => r) : V 1)) :=
      (show ContDiff ℝ ∞ _ from contDiff_euclidean.mpr (fun _ => contDiff_id)).continuous
    apply c.comp_continuousOn (f := fun z => phase z - t)
    exact (continuous_arctan.comp_continuousOn
      ((show Continuous (fun z : Sphere 2 => z.val 1) by fun_prop).continuousOn.div
        (show Continuous (fun z : Sphere 2 => z.val 0) by fun_prop).continuousOn
        (fun z hz => ne_of_gt hz))).sub continuousOn_const

end JointTopology.UnitIncidence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace JointTopology.UnitIncidence
open Incidence HandleData Real Set LocalDegree ChartSignSpec
open scoped ContDiff

def circle : Surface 1 ≃ₜ Sphere 2 where
  toFun x := ⟨x.val.val,x.property⟩
  invFun z := ⟨⟨z.val, by simp [Metric.mem_closedBall,z.property]⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk (fun z : Sphere 2 => show z.val ∈ P202.Cellular.Disk 2 by simp [Metric.mem_closedBall,z.property])).subtype_mk _

def angular (x : Surface 1) (hx : circle x ∈ hits) : Chart 1 x where
  e := (angleChart (phase (circle x))).trans circle.symm.toOpenPartialHomeomorph
  mem := by
    refine ⟨?_,mem_univ _⟩
    change phase (circle x) + 0 ∈ Ioo (-(π/2)) (π/2)
    rw [add_zero]
    exact arctan_mem_Ioo _
  center := by
    change circle.symm (point (phase (circle x) + 0)) = x
    rw [add_zero,point_phase _ ((in_annulus _ ⟨0,by simp⟩).mp hx).1,
      Homeomorph.symm_apply_apply]

def normal (x : Surface 1) : V 1 := projection (circle x)

def speed (x : Surface 1) : ℝ := if (circle x).val 0 = 1 then -1 else 3

lemma speed_ne (x : Surface 1) : speed x ≠ 0 := by
  unfold speed
  split <;> norm_num

def replicate : ℝ →L[ℝ] V 1 :=
  (show ℝ →ₗ[ℝ] V 1 from
    { toFun := fun r => WithLp.toLp 2 (fun _ => r)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

def evalZero := PiLp.proj 2 (fun _ : Fin 1 => ℝ) (0 : Fin 1) (𝕜 := ℝ)

lemma angular_normal (x : Surface 1) (hx : circle x ∈ hits) :
    ContDiffAt ℝ 1 (normal ∘ (angular x hx).e) 0 ∧
    HasFDerivAt (normal ∘ (angular x hx).e)
      (speed x • ContinuousLinearMap.id ℝ (V 1)) 0 := by
  let t := phase (circle x)
  have hp := (in_annulus (circle x) ⟨0,by simp⟩).mp hx
  have pe : point t = circle x := point_phase _ hp.1
  have c : cos t = (circle x).val 0 := congrArg (fun z : Sphere 2 => z.val 0) pe
  have s : sin t = (circle x).val 1 := congrArg (fun z : Sphere 2 => z.val 1) pe
  have pos : 0 < cos t := c.symm ▸ hp.1
  let u := fun v : V 1 => t + evalZero v
  let f := fun r : ℝ => slope (cos r) (sin r)
  have hu : u 0 = t := by simp [u]
  have df : HasDerivAt f (speed x) t := by
    have h := slope_derivative t pos
    rw [c,s,derivative_at_crossing _ _ (unit_eq _) hp.1 hp.2] at h
    exact h
  change ContDiffAt ℝ 1 (replicate ∘ f ∘ u) 0 ∧
    HasFDerivAt (replicate ∘ f ∘ u) (speed x • ContinuousLinearMap.id ℝ (V 1)) 0
  constructor
  · have cf : ContDiffAt ℝ 1 f (u 0) := by
      rw [hu]
      unfold f slope
      exact (Real.contDiff_sin.contDiffAt.mul (contDiffAt_const.sub
        (contDiffAt_const.mul Real.contDiff_cos.contDiffAt))).div
        Real.contDiff_cos.contDiffAt pos.ne'
    exact replicate.contDiff.contDiffAt.comp _ (cf.comp _ (contDiffAt_const.add
      evalZero.contDiff.contDiffAt))
  · have du : HasFDerivAt u evalZero 0 := (evalZero.hasFDerivAt).const_add t
    have h := replicate.hasFDerivAt.comp (0 : V 1) (df.comp_hasFDerivAt_of_eq _ du hu.symm)
    convert h using 1
    ext v i
    rw [Subsingleton.elim i 0]
    rfl

lemma transverse (x : Surface 1) (hx : circle x ∈ hits) :
    BeltCount.transverse (angular x hx) normal := by
  obtain ⟨c,d⟩ := angular_normal x hx
  refine ⟨c,?_⟩
  rw [d.fderiv]
  exact fun v => ⟨(speed x)⁻¹ • v,smul_inv_smul₀ (speed_ne x) v⟩

lemma chart_regular (x : Surface 1) (hx : circle x ∈ hits) :
    let γ := fun v : V 1 => ((angular x hx).e v).val.val
    ContDiffAt ℝ ∞ γ 0 ∧ Function.Injective (fderiv ℝ γ 0) := by
  intro γ
  have smooth : ContDiffAt ℝ ∞ γ 0 :=
    smoothPoint.contDiffAt.comp _ ((contDiffAt_const (c := phase (circle x))).add
      evalZero.contDiff.contDiffAt)
  let ψ := fun w : V 2 => replicate (slope (w 0) (w 1))
  have hp := (in_annulus (circle x) ⟨0,by simp⟩).mp hx
  have nz : γ 0 0 ≠ 0 := by
    unfold γ
    rw [(angular x hx).center]
    exact hp.1.ne'
  have cs (i : Fin 2) : ContDiffAt ℝ 1 (fun w : V 2 => w i) (γ 0) :=
    (contDiff_euclidean.mp contDiff_id i).contDiffAt
  have ds : ContDiffAt ℝ 1 ψ (γ 0) :=
    replicate.contDiff.contDiffAt.comp _ (((cs 1).mul (contDiffAt_const.sub
      (contDiffAt_const.mul (cs 0)))).div (cs 0) nz)
  have de := (ds.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : V 1)
    (smooth.differentiableAt (by simp)).hasFDerivAt
  have eq := de.unique (angular_normal x hx).2
  refine ⟨smooth,fun a b e => ?_⟩
  have h := congrArg (fderiv ℝ ψ (γ 0)) e
  change ((fderiv ℝ ψ (γ 0)).comp (fderiv ℝ γ 0)) a =
    ((fderiv ℝ ψ (γ 0)).comp (fderiv ℝ γ 0)) b at h
  rw [eq] at h
  change speed x • a = speed x • b at h
  simpa only [inv_smul_smul₀ (speed_ne x)] using congrArg ((speed x)⁻¹ • ·) h

lemma derivativeSign (x : Surface 1) (hx : circle x ∈ hits)
    (R : V 1 ≃L[ℝ] V 1) (h : Germ (normal ∘ (angular x hx).e) R) :
    LinearSignSpec.sign R = if hitOrder.symm ⟨circle x,hx⟩ = 1 then -1 else 1 := by
  have eq := h.2.2.unique (angular_normal x hx).2
  have el : R.toLinearEquiv.toLinearMap = speed x • (LinearMap.id : V 1 →ₗ[ℝ] V 1) :=
    congrArg ContinuousLinearMap.toLinearMap eq
  unfold LinearSignSpec.sign
  rw [LinearEquiv.coe_det,el,LinearMap.det_smul,LinearMap.det_id]
  simp only [middle_iff,DiskSpec.E,finrank_euclideanSpace_fin,pow_one,mul_one,speed]
  split <;> norm_num

open SurgeryData Topology Surgery.SDeckAction.Spec

/-- Two connected elementary traces with a common marked end. The
derivative signs here use increasing angular coordinates. -/
theorem facingTraces :
    ∃ (L M : Closed.{0} 2) (C : Cobordism L torus) (D : Cobordism torus M),
      ConnectedSpace C.W.X ∧ ConnectedSpace D.W.X ∧
      Nonempty (Trace twisted.framing D) ∧
      ∃ (a : Framing L 1 2) (T : Trace a C),
      T.step.endMap.insert = meridian.framing.a ∧
      let attach := fun x : Surface 1 => twisted.framing.a (footZero (circle x))
      let P := {x | C.outgoing.map (attach x) ∈ T.step.glue.block '' belt 1 2}
      (∀ x r, C.outgoing.map (attach x) = T.step.glue.block r → normal x = r.1.val) ∧
      ∃ (order : Fin 3 ≃ P) (α : ∀ x : P, Chart 1 x.val),
      (∀ x : P, BeltCount.transverse (α x) normal) ∧
      (∀ x : P, let γ := fun v : V 1 => ((α x).e v).val.val
                ContDiffAt ℝ ∞ γ 0 ∧ Function.Injective (fderiv ℝ γ 0)) ∧
      ∀ (x : P) (R : V 1 ≃L[ℝ] V 1), Germ (normal ∘ (α x).e) R →
        LinearSignSpec.sign R = if order.symm x = 1 then -1 else 1 := by
  obtain ⟨L,C,hC,a,T,mark⟩ := lowerTrace
  obtain ⟨M,D,hD,U⟩ := forwardTrace twisted
  refine ⟨L,M,C,D,hC,hD,U,a,T,mark,fun x => read_normal T.step mark (circle x),?_⟩
  let P := {x : Surface 1 | C.outgoing.map (twisted.framing.a (footZero (circle x))) ∈
    T.step.glue.block '' belt 1 2}
  let e : P ≃ hits := circle.toEquiv.subtypeEquiv (fun x => belt_iff T.step mark (circle x))
  exact ⟨hitOrder.trans e.symm,fun x => angular x.val (e x).property,
    fun x => transverse x.val (e x).property,fun x => chart_regular x.val (e x).property,
    fun x => derivativeSign x.val (e x).property⟩

abbrev Arc := ↥(Icc (-(√3/2)) (√3/2))
def arcX (y : Arc) := √(1-y.val^2)

lemma arc_bounds (y : Arc) : (1/2:ℝ)^2 ≤ 1-y.val^2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  nlinarith [mul_nonneg (sub_nonneg.mpr y.property.2) (sub_nonneg.mpr y.property.1)]

lemma arc_pos (y : Arc) : 1/2 ≤ arcX y := by
  exact Real.le_sqrt_of_sq_le (arc_bounds y)

def arcPoint (y : Arc) : Sphere 2 :=
  ⟨!₂[arcX y,y.val],by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow]
    change (arcX y)^2 + y.val^2 = 1
    rw [arcX,Real.sq_sqrt (by linarith [arc_bounds y])]
    ring⟩

lemma arcContinuous : Continuous arcPoint := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun y : Arc => (!₂[arcX y,y.val] : V 2))
  have c : Continuous (fun y : Arc => (arcX y,y.val)) := by unfold arcX; fun_prop
  have l : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (!₂[p.1,p.2] : V 2)) := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  exact l.continuous.comp c

lemma arcCovers (z : hits) : ∃ y, arcPoint y = z.val := by
  have p : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have b : z.val.val 1 ∈ Icc (-(√3/2)) (√3/2) := by
    rcases (hits_iff z.val).mp z.property with (⟨_,h⟩|⟨_,h⟩|⟨_,h⟩) <;>
      rw [h] <;> constructor <;> linarith
  refine ⟨⟨_,b⟩,Subtype.ext ?_⟩
  ext i
  fin_cases i
  · change √(1-z.val.val 1^2) = z.val.val 0
    rw [show 1-z.val.val 1^2 = z.val.val 0^2 by linarith [unit_eq z.val],
      Real.sqrt_sq ((in_annulus _ ⟨0,by simp⟩).mp z.property).1.le]
  · rfl

def arcDisk (y : Arc) : Disk 1 :=
  ⟨replicate (slope (arcX y) y.val),by
    have h := slope_bound (arcX y) y.val (unit_eq (arcPoint y)) (arc_pos y)
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one]
    change slope (arcX y) y.val ^ 2 ≤ (1 : ℝ)^2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _⟩

def arcBlock : C(Arc,Handle 1 2) where
  toFun y := free (arcPoint y,arcDisk y)
  continuous_toFun := by
    have c : Continuous arcX := by unfold arcX; fun_prop
    have d : Continuous (fun y : Arc => slope (arcX y) y.val) :=
      (continuous_subtype_val.mul (continuous_const.sub (continuous_const.mul c))).div c
        (fun y => by linarith [arc_pos y])
    exact ((replicate.continuous.comp d).subtype_mk (fun y => (arcDisk y).property)).prodMk
      ((continuous_subtype_val.comp arcContinuous).subtype_mk (fun y => (arcPoint y).property.le))

lemma arcBelt (y : Arc) (h : arcPoint y ∈ hits) : arcBlock y ∈ belt 1 2 := by
  have hz : slope (arcX y) y.val = 0 := ((in_annulus _ ⟨0,by simp⟩).mp h).2
  refine ⟨?_,(arcPoint y).property⟩
  change replicate (slope (arcX y) y.val) = 0
  rw [hz,map_zero]

lemma arcLevel {L : Closed.{0} 2} {C : Cobordism L torus} {a : Framing L 1 2}
    (T : Trace a C) (mark : T.step.endMap.insert = meridian.framing.a) (y : Arc) :
    C.outgoing.map (twisted.framing.a (footZero (arcPoint y))) =
      T.step.glue.block (arcBlock y) := by
  have e := T.step.newEnd (arcPoint y,arcDisk y)
  rw [mark] at e
  refine Eq.trans (congrArg C.outgoing.map ?_) e
  exact (in_annulus _ _).mpr ⟨show 0 < arcX y by linarith [arc_pos y],rfl⟩

/-- With no intervening strip, the three intersections of any lifted
upper circle are on one lifted lower belt. -/
lemma liftedHits {L : Closed.{0} 2} {C : Cobordism L torus} {a : Framing L 1 2}
    (T : Trace a C) (mark : T.step.endMap.insert = meridian.framing.a)
    {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    {p : D → B} (hp : regularCover p) (j : C.W.X → B)
    (l : C(Handle 1 2,D)) (hl : p ∘ l = j ∘ T.step.glue.block)
    (u : C(Surface 1,D))
    (hu : ∀ x, p (u x) = j (C.outgoing.map (twisted.framing.a (footZero (circle x))))) :
    ∃ l' : C(Handle 1 2,D), p ∘ l' = j ∘ T.step.glue.block ∧
      ∀ x, circle x ∈ hits → u x ∈ l' '' belt 1 2 := by
  have : ConnectedSpace Arc := isConnected_iff_connectedSpace.mp (isConnected_Icc (by linarith [Real.sqrt_nonneg 3]))
  let v : C(Arc,D) := ⟨fun y => u (circle.symm (arcPoint y)),
    u.continuous.comp (circle.symm.continuous.comp arcContinuous)⟩
  have cov := P202.Topology.covering_to_library hp.1
  let F : C(Arc × unitInterval,B) :=
    ⟨fun z => p (v z.1),cov.continuous.comp (v.continuous.comp continuous_fst)⟩
  have finish (y : Arc) : p (l (arcBlock y)) = F (y,1) := by
    change _ = p (u (circle.symm (arcPoint y)))
    rw [hu,circle.apply_symm_apply,arcLevel T mark]
    exact congrFun hl _
  obtain ⟨l',pl,hit⟩ := arcLift hp l arcBlock v F (fun _ => rfl) finish
  refine ⟨l',pl.trans hl,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := arcCovers ⟨circle x,hx⟩
  change arcPoint y = circle x at hy
  have e := hit ⟨fun z => v z.1,v.continuous.comp continuous_fst⟩
    (fun _ => rfl) (fun _ => rfl) y (arcBelt y (hy.symm ▸ hx))
  change u (circle.symm (arcPoint y)) ∈ _ at e
  rwa [hy,circle.symm_apply_apply] at e

end JointTopology.UnitIncidence

namespace JointTopology.UnitIncidence
open Incidence HandleData SurgeryData Set Surgery.SDeckAction.Spec

noncomputable def upperCircle (x : Surface 1) : torus.X := twisted.framing.a (footZero (circle x))

/-- Select the lower sheet before applying the matrix formula, uniformly
over the choices of lifted retraction used in that formula. -/
lemma liftedHitsAfterStrip {L : Closed.{0} 2} {C : Cobordism L torus} {a : Framing L 1 2}
    (T : Trace a C) (mark : T.step.endMap.insert = meridian.framing.a)
    {Y : Body.{0} 3} {G : Face Y torus} {s : C.W.X → Y.X}
    (strip : Extension C.outgoing G s)
    {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    {p : D → B} (hp : regularCover p) (j : Y.X → B) (hj : Continuous j)
    (l : C(Handle 1 2,D)) (hl : p ∘ l = (j ∘ s) ∘ T.step.glue.block)
    (u : C(Surface 1,D)) (hu : ∀ x, p (u x) = j (G.map (upperCircle x))) :
    ∃ l' : C(Handle 1 2,D), p ∘ l' = (j ∘ s) ∘ T.step.glue.block ∧
      ∀ x, circle x ∈ hits → ∀ v : unitInterval → D, Continuous v → v 0 = u x →
        (∀ t, p (v t) = j (Cocore.level strip (upperCircle x) (unitInterval.symm t))) →
        v 1 ∈ l' '' belt 1 2 := by
  have c : Continuous upperCircle :=
    twisted.framing.emb.continuous.comp (circle.continuous.prodMk continuous_const)
  obtain ⟨H,h0,proj,h1⟩ := HandleBoundary.slide strip hp j hj upperCircle c u hu
  let v : C(Surface 1,D) := ⟨fun x => H (x,1),
    H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨l',hl',hits'⟩ := liftedHits T mark hp (j ∘ s) l hl v h1
  refine ⟨l',hl',fun x hx w cw w0 pw => ?_⟩
  have levels : Cocore.level strip = HandleBoundary.atLevel strip := by
    cases strip <;> rfl
  have e : w = fun t => H (x,t) :=
    (P202.Topology.covering_to_library hp.1).eq_of_comp_eq cw
      (H.continuous.comp (continuous_const.prodMk continuous_id))
      (funext fun t => (pw t).trans ((congrArg (fun f => j (f (upperCircle x) (unitInterval.symm t))) levels).trans (proj (x,t)).symm)) 0 (w0.trans (h0 x).symm)
  rw [e]
  exact hits' x hx

end JointTopology.UnitIncidence

namespace JointTopology.UnitIncidence
open Incidence HandleData SurgeryData LayerData SUnitUpperGlue Set LocalDegree
open Homotopy.HCover.Spec P202Specs.Topology.SubgroupCover Surgery.SDeckAction.Spec

section
variable {L M : Closed.{0} 2} {C B : Cobordism L torus} {W : Cobordism L M}
    {a : Framing L 1 2} {s : C.W.X → B.W.X}

/-- The lower cut retains the original block coordinates through the added collar. -/
def lowerLayer (T : Trace a C) (strip : Extension C.outgoing B.outgoing s) :
    HandleLayer (cylinderCob T).outgoing B.outgoing 1 2 where
  dim := rfl
  cut := C.W
  outgoing := C.outgoing
  beforeStrip := T.step.glue.old
  marks := [(a,T.step.glue.block)]
  handles := .add (.start T.top id (Surgery.CollarLift.identity T.cylinder) rfl)
    a a T.step rfl (by simp) (by simp)
  afterStrip := s
  extension := strip

def upperLayer (H : Step B.outgoing W.outgoing twisted.framing) :
    HandleLayer B.outgoing W.outgoing 2 1 where
  dim := rfl
  cut := W.W
  outgoing := W.outgoing
  beforeStrip := H.glue.old
  marks := [(twisted.framing,H.glue.block)]
  handles := .add (.start B.outgoing id (Surgery.CollarLift.identity _) rfl)
    twisted.framing twisted.framing H rfl (by simp) (by simp)
  afterStrip := id
  extension := .skip

end

/-- Realize the crossings on a single connected two-layer cobordism.
The lift of the upper core determines a common translate of the lower belt. -/
theorem realizeGeometry : geometry := by
  obtain ⟨L,C,hC,a,T,mark⟩ := lowerTrace
  obtain ⟨B,s,⟨strip⟩,bs,M,W,hW,H,bh,hi,near⟩ :=
    SUnitUpperGlue.existsStep C hC T.collars torusConnected twisted.framing
  have base_eq : (H.glue.old ∘ s) ∘ C.incoming.map = W.incoming.map := by
    rw [Function.comp_assoc,bs,bh]
  obtain ⟨c,germ⟩ := Surgery.UnitIncoming.existsCollar T W _ hi base_eq near
  let P : TwoLayer W 1 := {
    collars := c
    initialLevel := L
    middle := torus
    initial := cylinderCob T
    cylinder := startProduct T
    intermediate := B
    lower := lowerLayer T strip
    upper := upperLayer H
    lowerBase := funext fun x =>
      (congrArg s ((congrArg T.step.glue.old ((startProduct T).base x).symm).trans
        (T.bottom x))).trans (congrFun bs x)
    upperBase := bh
    incomingGerm := germ }
  let i : {i // i ∈ P.lower.marks} := ⟨(a,T.step.glue.block),List.Mem.head []⟩
  let m : {m // m ∈ blocks P.upper} := ⟨(twisted.framing,H.glue.block),List.Mem.head []⟩
  obtain ⟨base,hp,hD,h,l,cl,pl,u,hu⟩ := UnitCoverData.existsLifts P i m
  let p : Total base → W.W.X := endpoint ⊥
  let v : C(Surface 1,Total base) := ⟨fun x => (u.map x.val).val,
    continuous_subtype_val.comp (u.map.hom.continuous.comp continuous_subtype_val)⟩
  have hv : ∀ x, p (v x) = H.glue.old (B.outgoing.map (upperCircle x)) :=
    upperBoundary P m u hu
  obtain ⟨l',pl',sheet⟩ := liftedHitsAfterStrip T mark strip hp H.glue.old
    H.glue.oldEmb.continuous ⟨l,cl⟩ pl v hv
  let A := {x : Surface 1 | C.outgoing.map (upperCircle x) ∈ T.step.glue.block '' belt 1 2}
  let e : A ≃ hits := circle.toEquiv.subtypeEquiv (fun x => belt_iff T.step mark (circle x))
  let α : ∀ x : A, Chart 1 x.val := fun x => angular x.val (e x).property
  obtain ⟨w,o,hw,ho,orientation⟩ := AngularOrientation.agreement
  refine ⟨L,M,W,P,hW,base,hp,hD,i,m,rfl,rfl,hitOrder.trans e.symm,normal,
    fun x => read_normal T.step mark (circle x),α,fun x => transverse x.val (e x).property,
    fun x => chart_regular x.val (e x).property,h,fun _ => ⇑l',?_,fun _ => o,
    fun _ => ho,u,w,hw,hu,?_,?_⟩
  · intro i'
    have hi' : i'.val ∈ [i.val] := i'.property
    have eq : i' = i := Subtype.ext (List.mem_singleton.mp hi')
    rw [eq]
    exact ⟨l'.continuous,pl'⟩
  · intro K hK slide y x
    let z : fullLift p (range H.glue.old) := ⟨(u.map x.val.val).val,u.mapsTo x.val.property⟩
    exact sheet x.val (e x).property (fun t => (K (t,z)).val)
      (continuous_subtype_val.comp (hK.1.comp (continuous_id.prodMk continuous_const)))
      (congrArg Subtype.val (hK.2.1 z)) (slide x.val)
  · intro ed v' x s' t R ht hs hR
    have hs1 := orientation ed x.val (α x)
      ⟨phase (circle x.val),Filter.Eventually.of_forall fun _ => rfl⟩ s' t ht hs
    rw [hs1,one_mul]
    exact derivativeSign x.val (e x).property R hR

/-- The three transverse intersections give the unit entry of the lifted differential. -/
theorem exampleExists : JointTopology.UnitIncidence.statement :=
  ofGeometry realizeGeometry

end JointTopology.UnitIncidence
