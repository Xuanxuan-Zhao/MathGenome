import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTower
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPathFib

noncomputable section
universe u
namespace JointTopology.Homotopy.HTower
open Spec HCG HReplacements ContinuousMap
open scoped unitInterval

private theorem pre {A B D : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] {a : A} {b : B} {f g : C(B,D)}
    (h : HomotopicRel f g {b}) (q : C(A,B)) (hq : q a = b) :
    HomotopicRel (f.comp q) (g.comp q) {a} := by
  obtain ⟨H⟩ := h
  refine ⟨{ toHomotopy := H.toHomotopy.compContinuousMap q
            prop' := ?_ }⟩
  rintro t x (rfl : x = a)
  exact H.eq_fst t (show q x ∈ ({b} : Set B) from hq)

private theorem deformPath {B D : Type u} [TopologicalSpace B] [TopologicalSpace D]
    [CompactlyGeneratedSpace B] [CompactlyGeneratedSpace D] (b : C(B,D)) (y : B) :
    HomotopicRel
      ((⟨constantPath b, continuous_constantPath b⟩ : C(B,mappingPath b)).comp
        ⟨pathSource b, continuous_pathSource b⟩)
      (.id _) {constantPath b y} := by
  obtain ⟨_, _, _, H, h0, h1, fix, _⟩ := HPathFib.shrink b
  refine ⟨{ toFun := fun p => H (forgetK.symm (p.2,p.1))
            continuous_toFun := H.continuous.comp
              ((HCGMaps.product (mappingPath b) I).comp continuous_swap)
            map_zero_left := h0
            map_one_left := h1
            prop' := ?_ }⟩
  intro t z hz
  rw [Set.mem_singleton_iff] at hz
  subst z
  exact fix y t

private theorem pathLift {A B D : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] [CompactlyGeneratedSpace A]
    (b : C(B,D)) (f : C(A,B)) (k : C(A,D)) (a : A)
    (h : HomotopicRel (b.comp f) k {a}) :
    ∃ L : C(A,mappingPath b), (∀ x, pathSource b (L x) = f x) ∧
      (∀ x, pathProj b (L x) = k x) ∧ L a = constantPath b (f a) := by
  obtain ⟨H⟩ := h
  let w : A → pathSpace D := fun x => forgetK.symm
    ⟨fun t => H (t,x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hw : Continuous w := (HCGMaps.paths w).2 (H.continuous.comp continuous_swap)
  have hs (x : A) : forgetK (w x) 0 = b (f x) := H.apply_zero x
  refine ⟨⟨fun x => forgetK.symm ⟨(f x,w x), hs x⟩,
    continuous_toK (Continuous.subtype_mk (f.continuous.prodMk hw) hs)⟩,
    fun _ => rfl, fun x => H.apply_one x, ?_⟩
  apply forgetK.injective
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply forgetK.injective
  exact ContinuousMap.ext fun t => H.eq_fst t (Set.mem_singleton a)

variable (X Y : Tower.{u}) (f : Maps X Y)

private abbrev Good (n : ℕ) :=
  {S : Stage (X.obj n) (Y.obj n) (f n) //
    Strict f → ∀ x, S.lift.val x = S.j.val ((f n).val x)}

private def initial : Good X Y f 0 :=
  ⟨{ E := Y.obj 0
     j := ⟨.id _, rfl⟩
     r := ⟨.id _, rfl⟩
     retract := fun _ => rfl
     deform := HomotopicRel.refl _
     lift := f 0
     first := fun _ => rfl
     compare := HomotopicRel.refl _ }, fun _ _ => rfl⟩

private theorem step (n : ℕ) (R : Good X Y f n)
    (H : HomotopyRel ((Y.down n).val.comp (f (n+1)).val)
      ((f n).val.comp (X.down n).val) {(X.obj (n+1)).pt}) :
    ∃ T : Good X Y f (n+1), Link (X.down n) (Y.down n) R.val T.val := by
  let S := R.val
  let b := S.j.val.comp (Y.down n).val
  let k := S.lift.val.comp (X.down n).val
  let a := (X.obj (n+1)).pt
  let y := (Y.obj (n+1)).pt
  let F := (f (n+1)).val
  obtain ⟨_, hc, fib⟩ := HPathFib.endpoint b
  have lifts : ∃ L : C((X.obj (n+1)).carrier,mappingPath b),
      (∀ x, pathSource b (L x) = F x) ∧
      (∀ x, pathProj b (L x) = k x) ∧ L a = constantPath b (F a) ∧
      (Strict f → ∀ x, L x = constantPath b (F x)) := by
    by_cases h : Strict f
    · refine ⟨(⟨constantPath b, continuous_constantPath b⟩ :
        C((Y.obj (n+1)).carrier,mappingPath b)).comp F,
        fun _ => rfl, ?_, rfl, fun _ _ => rfl⟩
      intro x
      exact (congrArg S.j.val (h n x)).trans (R.property h _).symm
    · have h₁ : HomotopicRel (b.comp F)
          (S.j.val.comp ((f n).val.comp (X.down n).val)) {a} :=
        ⟨H.compContinuousMap S.j.val⟩
      have h₂ := pre S.compare (X.down n).val (X.down n).property
      obtain ⟨L, hL, hp, ha⟩ := pathLift b F k a (h₁.trans h₂)
      exact ⟨L, hL, hp, ha, fun e => (h e).elim⟩
  obtain ⟨L, hL, hp, ha, hs⟩ := lifts
  have base : L a = constantPath b y :=
    ha.trans (congrArg (constantPath b) (f (n+1)).property)
  let E : Space := { carrier := mappingPath b, pt := constantPath b y }
  let j : basedMap y E.pt := ⟨⟨constantPath b, continuous_constantPath b⟩, rfl⟩
  let r : basedMap E.pt y := ⟨⟨pathSource b, continuous_pathSource b⟩, rfl⟩
  have d : HomotopicRel (j.val.comp r.val) (.id _) {E.pt} := deformPath b y
  have c := pre d L base
  have eq : r.val.comp L = F := ContinuousMap.ext hL
  have cmp : HomotopicRel (j.val.comp F) L {a} := by
    rw [← eq]
    exact c
  let T : Stage (X.obj (n+1)) (Y.obj (n+1)) (f (n+1)) :=
    ⟨E, j, r, fun _ => rfl, d, ⟨L,base⟩, hL, cmp⟩
  have hb : b y = S.E.pt :=
    (congrArg S.j.val (Y.down n).property).trans S.j.property
  exact ⟨⟨T,hs⟩, ⟨⟨pathProj b,hc⟩,hb⟩, fib, hp, fun _ => rfl,
    Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem replace : replaceType.{u} := by
  intro X Y f H
  let S : ∀ n, Good X Y f n := Nat.rec (motive := Good X Y f)
    (initial X Y f) (fun n R => (step X Y f n R (H n)).choose)
  exact ⟨fun n => (S n).val, ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl⟩,
    fun n => (step X Y f n (S n) (H n)).choose_spec,
    fun h n => (S n).property h⟩

end JointTopology.Homotopy.HTower
