import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BClutch
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPi
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
namespace JointTopology.Bundles.Clutch
open Specs.Geo0702.Core.Principal P202Specs.Topology Topology unitInterval
open JointTopology.Homotopy
open private pullCube pull_surjective pull_homotopy from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
set_option maxHeartbeats 800000
variable {n : ℕ} {G E F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace E] [TopologicalSpace F]
set_option backward.isDefEq.respectTransparency false
private abbrev Ball (n : ℕ) := {v : Horizontal n // ‖v‖ ≤ 1}
private abbrev Side (n : ℕ) (i : Bool) := ↥(half (n := n) i)

private def flat {i : Bool} (x : Side n i) : Ball n :=
  ⟨x.val.val.1, by nlinarith [x.val.property, sq_nonneg x.val.val.2]⟩

private def cap (i : Bool) (v : Ball n) : Side n i :=
  ⟨⟨(v.val, if i then √(1 - ‖v.val‖^2) else -√(1 - ‖v.val‖^2)), by
    have e := Real.sq_sqrt (show 0 ≤ 1 - ‖v.val‖^2 by
      nlinarith [v.property, norm_nonneg v.val])
    cases i <;> simp [e]⟩, by cases i <;> simp [half, Real.sqrt_nonneg]⟩

private lemma cap_flat {i : Bool} (x : Side n i) : cap i (flat x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext rfl ?_
  have e : 1 - ‖x.val.val.1‖^2 = x.val.val.2^2 := by linarith [x.val.property]
  cases i
  · have h : x.val.val.2 ≤ 0 := x.property
    simp [cap,flat,e,Real.sqrt_sq_eq_abs,abs_of_nonpos h]
  · have h : 0 ≤ x.val.val.2 := x.property
    simp [cap,flat,e,Real.sqrt_sq h]

private lemma cap_cont (i : Bool) : Continuous (cap (n := n) i) := by
  unfold cap
  cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

private def segmentCap {i : Bool} (b x : Side n i) (t : I) : Side n i :=
  cap i ⟨(1-t.val) • (flat b).val + t.val • (flat x).val, by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
      Real.norm_of_nonneg t.property.1]
    nlinarith [(flat b).property, (flat x).property, t.property.1, t.property.2]⟩

@[simp] private lemma seg0 {i : Bool} (b x : Side n i) : segmentCap b x 0 = b := by
  unfold segmentCap
  convert cap_flat b using 2
  exact Subtype.ext (by simp)
@[simp] private lemma seg1 {i : Bool} (b x : Side n i) : segmentCap b x 1 = x := by
  unfold segmentCap
  convert cap_flat x using 2
  exact Subtype.ext (by simp)
@[simp] private lemma segSame {i : Bool} (b : Side n i) (t : I) : segmentCap b b t = b := by
  unfold segmentCap
  convert cap_flat b using 2
  exact Subtype.ext (by simp [← add_smul])

private lemma segCont {i : Bool} (b : Side n i) :
    Continuous (fun z : Side n i × I => segmentCap b z.1 z.2) := by
  unfold segmentCap
  apply (cap_cont i).comp
  unfold flat
  fun_prop

private def unitRim (v : Horizontal n) (h : ‖v‖ = 1) : Rim n :=
  ⟨⟨(v,0), by simp [h]⟩,rfl⟩

private lemma rimExt {x y : Rim n} (e : x.val.val.1 = y.val.val.1) : x = y :=
  Subtype.ext (Subtype.ext (Prod.ext e (x.property.trans y.property.symm)))

private def rimHomeo (n : ℕ) : ↥(Metric.sphere (0 : Horizontal n) 1) ≃ₜ Rim n where
  toFun v := unitRim v.val (by simp)
  invFun x := ⟨x.val.val.1, by simp [horizontal_ne]⟩
  left_inv _ := rfl
  right_inv _ := rimExt rfl
  continuous_toFun := by unfold unitRim; fun_prop
  continuous_invFun := by fun_prop

private def cone (z : I × Rim n) : Ball n :=
  ⟨z.1.val • z.2.val.val.1, by
    rw [norm_smul, horizontal_ne, mul_one, Real.norm_of_nonneg z.1.property.1]
    exact z.1.property.2⟩

private lemma coneNorm (z : I × Rim n) : ‖(cone z).val‖ = z.1.val := by
  simp [cone,norm_smul,horizontal_ne,Real.norm_of_nonneg z.1.property.1]

private lemma coneQuot (b : Rim n) : IsQuotientMap (cone (n := n)) := by
  let : CompactSpace (Rim n) := (rimHomeo n).compactSpace
  refine .of_surjective_continuous ?_ (by unfold cone; fun_prop)
  intro v
  by_cases h : v.val = 0
  · exact ⟨(0,b),Subtype.ext (by simp [cone,h])⟩
  have k := norm_ne_zero_iff.mpr h
  refine ⟨(⟨‖v.val‖,norm_nonneg _,v.property⟩,unitRim (‖v.val‖⁻¹ • v.val)
    (by simp [norm_smul, inv_mul_cancel₀ k])), Subtype.ext ?_⟩
  exact smul_inv_smul₀ k _

variable {b : Rim n}
private lemma extendGauge {g h : Transition b G} (H : g.BasedHomotopy h) :
    ∃ u : C(Side n false,G), ∀ x, u (edge false x) = (g.map x)⁻¹ * h.map x := by
  let v : C(I × Rim n,G) := ⟨fun z => (g.map z.2)⁻¹ * H z, by fun_prop⟩
  have hv : Function.FactorsThrough v cone := by
    rintro ⟨s,x⟩ ⟨t,y⟩ e
    have st : s = t := Subtype.ext ((coneNorm (s,x)).symm.trans
      ((congrArg (fun a => ‖a.val‖) e).trans (coneNorm (t,y))))
    subst t
    by_cases hs : s = 0
    · subst s
      simp [v]
    have hn : s.val ≠ 0 := fun k => hs (Subtype.ext k)
    have xy : x = y := rimExt (smul_right_injective (Horizontal n) hn (congrArg Subtype.val e))
    rw [xy]
  let Q : C(I × Rim n, Ball n) := ⟨cone, by unfold cone; fun_prop⟩
  have hQ : IsQuotientMap Q := coneQuot b
  let w := hQ.lift v hv
  refine ⟨⟨fun x => w (flat x), w.continuous.comp (by unfold flat; fun_prop)⟩, fun x => ?_⟩
  have e : flat (edge false x) = cone (1,x) := Subtype.ext (by simp [cone,flat,edge])
  change w (flat _) = _
  rw [e]
  exact (ContinuousMap.congr_fun (hQ.lift_comp v hv) (1,x)).trans (by simp [v])

private lemma fromGauge {g h : Transition b G} {d : Bool} (H : Gauge b g.map h.map d) :
    ∃ a : G, (d = true → a = 1) ∧ Nonempty (((conjMap a).comp g).BasedHomotopy h) := by
  obtain ⟨u,hu,h1,he⟩ := H
  let v (i : Bool) (z : I × Rim n) := u i (segmentCap (edge i b) (edge i z.2) z.1)
  have cv (i : Bool) : Continuous (v i) :=
    (u i).continuous.comp ((segCont (edge i b)).comp
      (show Continuous (fun z : I × Rim n => (edge i z.2,z.1)) by unfold edge; fun_prop))
  refine ⟨_,h1,⟨{ toFun := fun z => (v true z)⁻¹ * g.map z.2 * v false z
                  continuous_toFun := ((cv true).inv.mul (g.map.continuous.comp continuous_snd)).mul (cv false)
                  map_zero_left := ?_
                  map_one_left := ?_
                  prop' := ?_ }⟩⟩
  · intro x
    simp [v,hu,PointedMap.comp,conjMap]
  · intro x
    simp [v,he x]
  · intro t x hx
    obtain rfl : x = b := hx
    simp [v,hu,PointedMap.comp,conjMap,g.point]

private lemma toGauge {g h : Transition b G} {d : Bool} (a : G) (ha : d = true → a = 1)
    (H : ((conjMap a).comp g).BasedHomotopy h) : Gauge b g.map h.map d := by
  obtain ⟨u,hu⟩ := extendGauge H
  let v : ∀ i, C(Side n i,G)
    | true => ContinuousMap.const _ a
    | false => ⟨fun x => a * u x, by fun_prop⟩
  refine ⟨v,?_,ha,?_⟩
  · change a = a * u _
    rw [hu,PointedMap.point,h.point]
    simp
  · intro x
    change h.map x = a⁻¹ * g.map x * (a * u _)
    rw [hu]
    simp [PointedMap.comp,conjMap,mul_assoc]

omit [IsTopologicalGroup G] in
private lemma hasSections (B : PrincipalBundle G (Sphere n) E) (p : E)
    (hp : B.proj p = b.val) : Nonempty (Sections B) := by
  choose c _ hc using B.covers
  have num : NumerablePrincipal B :=
    ⟨Sphere n, fun x => (c x).baseSet,
      paracompactNumerable _ (fun x => (c x).isOpen_baseSet) (fun x => ⟨x,hc x⟩),
      fun x => ⟨c x,rfl⟩⟩
  have lifts := (Covering.principal.{0,0} B num).1.2.1
  have aux (i : Bool) : ∃ s : C(Side n i,E), ∀ x, B.proj (s x) = x.val := by
    let H : C(Side n i × I,Sphere n) :=
      ⟨fun z => (segmentCap (edge i b) z.1 z.2).val, continuous_subtype_val.comp (segCont _)⟩
    obtain ⟨l,_,hl,_⟩ := lifts (Side n i) H (ContinuousMap.const _ p)
      (fun x => by simp [H,hp,edge])
    exact ⟨⟨fun x => l (x,1),by fun_prop⟩,fun x => (hl (x,1)).trans (by simp [H])⟩
  choose s hs using aux
  exact ⟨⟨s,hs⟩⟩

private lemma conjOne (g : Transition b G) : (conjMap 1).comp g = g := by
  cases g
  simp [PointedMap.comp,conjMap, ContinuousMap.ext_iff]

theorem framed : framedType := by
  intro n hn b G _ _ _
  refine ⟨?_, fun g => construct hn b g.map g.point, ?_⟩
  · intro E _ B
    obtain ⟨c,_,hc⟩ := B.covers b.val
    refine ⟨⟨_,c.section_proj ⟨b.val,hc⟩⟩,fun p hp => ?_⟩
    obtain ⟨S⟩ := hasSections B p hp
    obtain ⟨g,hg,H,_⟩ := recover B S b p hp
    exact ⟨⟨g,hg⟩,H⟩
  · intro E F _ _ B D p q g h H K
    have e := compare B D p q b g.map h.map H K true
    simp only [forall_const] at e
    rw [e]
    constructor
    · intro u
      obtain ⟨a,ha,v⟩ := fromGauge (g := g) (h := h) u
      rwa [ha rfl,conjOne] at v
    · rintro ⟨v⟩
      exact toGauge (g := g) (h := h) 1 (fun _ => rfl) (by rwa [conjOne])

private lemma ptExt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {f g : PointedMap X Y x y} (h : ∀ z, f.map z = g.map z) : f = g := by
  have e := ContinuousMap.ext h
  cases f
  cases g
  cases e
  rfl

private lemma orbitsOf {X : Type} (L : Transition b G → X)
    (A : X → PathComponents G → X) (sur : Function.Surjective L)
    (eq : ∀ g h, L g = L h ↔ Nonempty (g.BasedHomotopy h))
    (act : ∀ g a, L ((conjMap a).comp g) = A (L g) (ZerothHomotopy.mk a)) :
    Orbits L A := by
  refine ⟨sur,eq,act,?_,?_,?_⟩
  · intro x
    obtain ⟨g,rfl⟩ := sur x
    exact (act g 1).symm.trans (congrArg L (conjOne g))
  · intro x a c
    obtain ⟨g,rfl⟩ := sur x
    obtain ⟨u,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨v,rfl⟩ := ZerothHomotopy.mk_surjective c
    change A (L g) (ZerothHomotopy.mk (u*v)) = _
    rw [← act,← act,← act]
    apply congrArg L
    apply ptExt
    intro z
    simp [conjMap,PointedMap.comp,mul_assoc]
  · intro E F _ _ B D p q g h H K
    have e := compare B D p q b g.map h.map H K false
    constructor
    · rintro ⟨i⟩
      obtain ⟨a,_,v⟩ := fromGauge (g := g) (h := h) (e.mp ⟨i,by simp⟩)
      exact ⟨_, ((eq _ _).mpr v).symm.trans (act g a)⟩
    · rintro ⟨a,ha⟩
      obtain ⟨u,rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨v⟩ := (eq _ _).mp ((act g u).trans ha.symm)
      exact ⟨(e.mpr (toGauge (g := g) (h := h) u (by simp) v)).choose⟩

open scoped RealInnerProductSpace OnePoint
open Submodule
private lemma moveMark (r : ℕ) (p : JointTopology.Homotopy.C1_1.Spec.Sphere (r+1))
    (b : Rim (r+2)) : ∃ e : JointTopology.Homotopy.C1_1.Spec.Sphere (r+1) ≃ₜ Rim (r+2),
      e p = b := by
  let R := (ℝ ∙ (p.val - b.val.val.1))ᗮ.reflection
  let e : JointTopology.Homotopy.C1_1.Spec.Sphere (r+1) ≃ₜ
      JointTopology.Homotopy.C1_1.Spec.Sphere (r+1) :=
    R.toHomeomorph.subtype (by intro x; change x ∈ Metric.sphere 0 1 ↔ R x ∈ Metric.sphere 0 1
                               simp)
  refine ⟨e.trans (rimHomeo _), rimExt ?_⟩
  exact reflection_sub (by rw [horizontal_ne]; simp)

private lemma conjPath {a c : G} (P : Path a c) :
    Nonempty ((conjMap a).BasedHomotopy (conjMap c)) := by
  refine ⟨{ toFun := fun z => (P z.1)⁻¹ * z.2 * P z.1
            continuous_toFun := by fun_prop
            map_zero_left := by simp [conjMap]
            map_one_left := by simp [conjMap]
            prop' := ?_ }⟩
  intro t x hx
  obtain rfl : x = 1 := hx
  simp [conjMap]

theorem higher : higherType := by
  intro r b G _ _ _
  obtain ⟨e,_,q,hq,hb,hf,_,_⟩ := HCubeSphere.oriented r
  obtain ⟨d,hd⟩ := moveMark r (e ∞) b
  let Q : C(UnitCube (r+1), Rim (r+2)) := ⟨d ∘ q,d.continuous.comp q.continuous⟩
  have hQ : IsQuotientMap Q := d.isQuotientMap.comp hq
  have hB (t) : Q t = b ↔ t ∈ CubeBoundary (r+1) := by
    rw [← hd]
    exact d.injective.eq_iff.trans (hb t)
  have hF (s t) (h : Q s = Q t) : s = t ∨ Q s = b :=
    (hf s t (d.injective h)).imp_right (fun k => (congrArg d k).trans hd)
  let A (x : HigherPi (r+1) G 1) := ZerothHomotopy.lift
    (fun a : G => higherInduced r (conjMap a) x)
    (fun _ _ P => DFunLike.congr_fun
      (JointTopology.Homotopy.C1_1.maps.{0,0,0}.2.2 r G G 1 1 _ _ (conjPath P)) x)
  refine ⟨Q,pullCube hB,A,hQ,hB,hF,fun _ => rfl,fun _ _ => rfl,?_⟩
  apply orbitsOf
  · exact (JointTopology.Homotopy.C1_1.representatives.1 r G 1).comp
      (pull_surjective hQ hB hF)
  · intro g h
    exact (JointTopology.Homotopy.C1_1.representatives.2 _ G 1 _ _).trans
      (pull_homotopy hQ hB hF g h)
  · intro g a
    exact (P202.Topology.higherInducedFormula r G G 1 1 (conjMap a) (pullCube hB g)).symm

private lemma twoPoints (b : Rim 1) :
    ∃ c : Rim 1, c ≠ b ∧ ∀ x, x = b ∨ x = c := by
  let c := unitRim (-b.val.val.1) (by rw [norm_neg,horizontal_ne])
  have norm (x : Rim 1) : |x.val.val.1 0| = 1 := by
    simpa [EuclideanSpace.norm_eq,Fin.sum_univ_one,Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs] using horizontal_ne x
  refine ⟨c,?_,?_⟩
  · intro h
    have k : -b.val.val.1 0 = b.val.val.1 0 := congrArg (fun x : Rim 1 => x.val.val.1 0) h
    have u : b.val.val.1 0 = 0 := by linarith
    simpa [u] using norm b
  intro x
  rcases abs_eq_abs.mp ((norm x).trans (norm b).symm) with h|h
  · left
    apply rimExt
    ext i
    fin_cases i
    exact h
  · right
    apply rimExt
    ext i
    fin_cases i
    exact h

theorem circle : circleType := by
  classical
  intro b G _ _ _
  obtain ⟨c,hc,all⟩ := twoPoints b
  have : Finite (Rim 1) := Finite.of_surjective (fun i : Bool => if i then b else c)
    (fun x => (all x).elim (fun h => ⟨true,h.symm⟩) (fun h => ⟨false,h.symm⟩))
  have : DiscreteTopology (Rim 1) := inferInstance
  refine ⟨c,hc,all,orbitsOf _ _ ?_ ?_ (fun g a => rfl)⟩
  · intro x
    obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective x
    refine ⟨⟨⟨fun z => if z = b then 1 else a,continuous_of_discreteTopology⟩,by simp⟩,?_⟩
    simp [hc]
  · intro g h
    constructor
    · intro e
      have j : Joined (g.map c) (h.map c) := Quotient.exact e
      obtain ⟨P⟩ := j
      refine ⟨{ toFun := fun z => if z.2 = b then 1 else P z.1
                continuous_toFun := ?_
                map_zero_left := ?_
                map_one_left := ?_
                prop' := ?_ }⟩
      · apply continuous_prod_of_discrete_right.mpr
        intro x
        by_cases k : x = b
        · simpa [k] using (continuous_const : Continuous (fun _ : I => (1 : G)))
        · simpa [k] using P.continuous
      · intro x
        rcases all x with k|k <;> simp [k,hc,g.point]
      · intro x
        rcases all x with k|k <;> simp [k,hc,h.point]
      · intro t x hx
        obtain rfl : x = b := hx
        simp [g.point]
    · rintro ⟨H⟩
      exact ZerothHomotopy.sound (H.toHomotopy.evalAt c)

end JointTopology.Bundles.Clutch
