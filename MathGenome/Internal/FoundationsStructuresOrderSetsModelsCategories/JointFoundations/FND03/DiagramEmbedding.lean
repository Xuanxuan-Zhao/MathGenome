import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DiagramEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedTransport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValuedSyntax
import Mathlib.Order.Zorn

open Filter Set Cardinal
namespace JointFoundations.FND03.Sorted
universe u v w i k
variable {L : Signature.{0,0}} {M : Model.{0,0,v} L} {V : Type u} {τ : V → L.S}
  {I : Type i} {U : Ultrafilter I} {s : L.S}

def LimitTuple (M : Model L) (U : Ultrafilter I) (a : I → Assignment M τ)
    (b : Assignment M τ) : Prop :=
  ∀ p : Formula L τ, (∀ᶠ i in U.toFilter, Holds M p (a i)) → Holds M p b

lemma LimitTuple.pushOne {κ : Cardinal.{k}} (hs : Saturated M κ)
    (hv : HasCardinalLT V κ) {a : I → Assignment M τ} {b : Assignment M τ}
    (h : LimitTuple M U a b) (x : I → M.D s) :
    ∃ y, LimitTuple M U (fun i => push M (a i) (x i)) (push M b y) := by
  let T := {p : Formula L (extend τ s) | ∀ᶠ i in U.toFilter, Holds M p (push M (a i) (x i))}
  have aux (q : Finset T) : ∃ y : M.D s, ∀ p : T, p ∈ q → Holds M p.val (push M b y) := by
    obtain ⟨p,hp,_⟩ := finite_conj (M := M) (N := M) _ (q.finite_toSet.image Subtype.val)
    have he : ∀ᶠ i in U.toFilter, ∀ j : q, Holds M j.val.val (push M (a i) (x i)) :=
      eventually_all.mpr fun j => j.val.property
    have hex := h (abstractOne s p) (he.mono fun i hi =>
      (abstractOne_holds _ _ _).mpr ⟨x i,(hp _).mpr (by
        rintro _ ⟨j,hj,rfl⟩
        exact hi ⟨j,hj⟩)⟩)
    obtain ⟨y,hy⟩ := (abstractOne_holds _ _ _).mp hex
    exact ⟨y,fun j hj => (hp _).mp hy _ ⟨j,hj,rfl⟩⟩
  choose z hz using aux
  obtain ⟨y,hy⟩ := sortedLimitVars hs b hv (Ultrafilter.of atTop) z
  exact ⟨y,fun p hp => (hy p).mpr ((eventual_mem (⟨p,hp⟩ : T)).mono
    fun q hq => hz q ⟨p,hp⟩ hq)⟩

private lemma termStable {J : Type*} {F : Filter J} (P : J → V → Prop)
    (h : ∀ x, ∀ᶠ j in F, P j x) (t : Term L τ s) :
    ∀ᶠ j in F, ∀ a b : Assignment M τ, (∀ x, P j x → a x = b x) →
      eval M a t = eval M b t := by
  induction t with
  | var x => exact (h x).mono fun _ hx _ _ e => e x hx
  | app f ts ih =>
    filter_upwards [eventually_all.mpr ih] with j hj a b e
    rw [eval, eval]
    exact congrArg (M.func f) (funext fun i => hj i a b e)

private lemma formulaStable {J : Type*} {F : Filter J} (P : J → V → Prop)
    (h : ∀ x, ∀ᶠ j in F, P j x) {Γ} (p : BFormula L τ Γ) :
    ∀ᶠ j in F, ∀ a b : Assignment M τ, (∀ x, P j x → a x = b x) →
      ∀ e, Satisfies M a p e ↔ Satisfies M b p e := by
  have aux {Δ} {d} (t : Term L (context (L := L) τ Δ) d) :
      ∀ᶠ j in F, ∀ a b : Assignment M τ, (∀ x, P j x → a x = b x) →
        ∀ e, eval M (env M a e) t = eval M (env M b e) t := by
    filter_upwards [termStable (M := M) (fun j => Sum.elim (P j) (fun _ => True))
      (by rintro (x|x); exact h x; exact Eventually.of_forall fun _ => trivial) t] with j hj a b hab e
    apply hj
    rintro (x|x) hx
    · exact hab x hx
    · rfl
  induction p with
  | bot => exact Eventually.of_forall fun _ _ _ _ _ => Iff.rfl
  | eq t r =>
    filter_upwards [aux t, aux r] with j ht hr a b e η
    rw [Satisfies,Satisfies,ht a b e η,hr a b e η]
  | rel R ts =>
    filter_upwards [eventually_all.mpr (fun i => aux (ts i))] with j hj a b e η
    rw [Satisfies,Satisfies]
    exact iff_of_eq (congrArg (M.rel R) (funext fun i => hj i a b e η))
  | imp _ _ ih ik =>
    filter_upwards [ih,ik] with j hj hk a b e η
    exact imp_congr (hj a b e η) (hk a b e η)
  | ex _ _ ih =>
    filter_upwards [ih] with j hj a b e η
    exact exists_congr fun x => hj a b e (cons M x η)

variable {K : Type w}

abbrev tupleSort (τ : V → L.S) (K : Type w) (s : L.S) : K ⊕ V → L.S :=
  Sum.elim (fun _ => s) τ

def tuple (M : Model L) (τ : V → L.S) (s : L.S) (a : Assignment M τ) (b : K → M.D s) :
    Assignment M (tupleSort (L := L) τ K s)
  | .inl x => b x
  | .inr j => a j

open scoped Classical in
/-- Realize the ultrafilter limit over fixed parameters. Partial tuples use a fixed
    default outside their domains. Formula stability handles unions of chains. -/
theorem saturatedTuple {κ : Cardinal.{k}} (hs : Saturated M κ)
    (hv : HasCardinalLT (K ⊕ V) κ) (a : Assignment M τ)
    (U : Ultrafilter I) (f : I → K → M.D s) :
    ∃ b, LimitTuple M U (fun i => tuple M τ s a (f i)) (tuple M τ s a b) := by
  let d := Classical.choice (M.inhabitedSort s)
  let dom (G : Set (K × M.D s)) (x : K) := ∃ y, (x,y) ∈ G
  let A (G : Set (K × M.D s)) (i : I) :=
    tuple M τ s a (fun x => if dom G x then f i x else d)
  let T := {G : Set (K × M.D s) | ∃ b : K → M.D s,
    (∀ x y, (x,y) ∈ G → b x = y) ∧ (∀ x, ¬ dom G x → b x = d) ∧
      LimitTuple M U (A G) (tuple M τ s a b)}
  have empty : ∅ ∈ T := by
    refine ⟨fun _ => d, by simp, fun _ _ => rfl, fun p hp => ?_⟩
    obtain ⟨i,hi⟩ := hp.exists
    simpa [A,dom] using hi
  have upper (c : Set (Set (K × M.D s))) (hc : c ⊆ T) (chain : IsChain (· ⊆ ·) c)
      (hne : c.Nonempty) : ∃ G ∈ T, ∀ H ∈ c, H ⊆ G := by
    let G := ⋃₀ c
    have sub (j : c) : j.val ⊆ G := subset_sUnion_of_mem j.property
    refine ⟨G,?_,fun H hH => sub ⟨H,hH⟩⟩
    let b (x : K) := if h : dom G x then h.choose else d
    have hb (x y) (h : (x,y) ∈ G) : b x = y := by
      have hx : dom G x := ⟨y,h⟩
      rw [show b x = hx.choose from dite_eq_left hx]
      obtain ⟨H,hH,h1⟩ := mem_sUnion.mp hx.choose_spec
      obtain ⟨J,hJ,h2⟩ := mem_sUnion.mp h
      obtain ⟨R,hR,hH',hJ'⟩ := chain.directedOn H hH J hJ
      obtain ⟨z,hz,_⟩ := hc hR
      exact (hz _ _ (hH' h1)).symm.trans (hz _ _ (hJ' h2))
    have hd (x) (h : ¬ dom G x) : b x = d := dite_eq_right h
    refine ⟨b,hb,hd,fun p hp => ?_⟩
    let : Nonempty c := hne.to_subtype
    let : IsDirectedOrder c := ⟨chain.directedOn.directed_val⟩
    let P (j : c) : K ⊕ V → Prop := Sum.elim (fun x => dom G x → dom j.val x) (fun _ => True)
    have ep : ∀ x, ∀ᶠ j in (atTop : Filter c), P j x := by
      rintro (x|x)
      · by_cases hx : dom G x
        · obtain ⟨y,hy⟩ := hx
          obtain ⟨H,hH,h⟩ := mem_sUnion.mp hy
          exact eventually_atTop.mpr ⟨⟨H,hH⟩,fun j hj _ => ⟨y,hj h⟩⟩
        exact Eventually.of_forall fun _ h => (hx h).elim
      exact Eventually.of_forall fun _ => trivial
    obtain ⟨j,hj⟩ := (formulaStable (M := M) P ep p).exists
    obtain ⟨z,hz,hzd,hl⟩ := hc j.property
    have he (x : K) (h : P j (.inl x)) : dom G x ↔ dom j.val x :=
      ⟨h,fun ⟨y,hy⟩ => ⟨y,sub j hy⟩⟩
    apply (hj (tuple M τ s a z) _ ?_ _).mp
    · apply hl
      filter_upwards [hp] with i hi
      apply (hj (A G i) (A j.val i) ?_ _).mp hi
      rintro (x|x) hx
      · simp only [A,tuple,he x hx]; rfl
      · rfl
    · rintro (x|x) hx
      · by_cases h : dom G x
        · obtain ⟨y,hy⟩ := (he x hx).mp h
          exact (hz x y hy).trans (hb x y (sub j hy)).symm
        exact (hzd x (mt (he x hx).mpr h)).trans (hd x h).symm
      · rfl
  obtain ⟨G,_,hG⟩ := zorn_subset_nonempty T upper ∅ empty
  obtain ⟨b,hb,hd,hl⟩ := hG.prop
  have full (x : K) : dom G x := by
    by_contra hx
    obtain ⟨y,hy⟩ := hl.pushOne hs hv (fun i => f i x)
    let H := insert (x,y) G
    let z (j : K) := if j = x then y else b j
    have dm (j) : dom H j ↔ j = x ∨ dom G j := by simp [dom,H,exists_or]
    have hH : H ∈ T := by
      refine ⟨z,?_,?_,?_⟩
      · rintro j t (h|h)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          simp [z]
        · have ne : j ≠ x := by rintro rfl; exact hx ⟨t,h⟩
          exact (ite_eq_right ne).trans (hb j t h)
      · intro j h
        simp only [dm,not_or] at h
        exact (ite_eq_right h.1).trans (hd j h.2)
      · let r : Ren (L := L) (tupleSort (L := L) τ K s)
            (extend (tupleSort (L := L) τ K s) s) :=
          ⟨fun j => if j = .inl x then none else some j, by
            intro j
            split
            · subst j; rfl
            · rfl⟩
        intro p hp
        apply (reindex_holds r p _ (push M (tuple M τ s a b) y) ?_).mp
        · apply hy
          filter_upwards [hp] with i hi
          apply (reindex_holds r p (A H i) (push M (A G i) (f i x)) ?_).mpr hi
          rintro (j|j)
          · by_cases e : j = x
            · subst j; simp [r,A,tuple,dm]; rw [ite_eq_left rfl]; rfl
            · simp [r,A,tuple,dm,e]; rw [ite_eq_right (by simpa using e)]; rfl
          · rfl
        · rintro (j|j)
          · by_cases e : j = x
            · subst j; simp [r,tuple,z]; rw [ite_eq_left rfl]; rfl
            · simp [r,tuple,z,e]; rw [ite_eq_right (by simpa using e)]; rfl
          · rfl
    exact hx ⟨y,hG.le_of_ge hH (subset_insert _ _) (mem_insert _ _)⟩
  refine ⟨b,?_⟩
  simpa [A,full] using hl

end JointFoundations.FND03.Sorted

namespace JointFoundations.FND03.Valued
open Sorted ValuedSyntax.VFSort
universe u v w k

theorem immediateSides : immediateSidesType.{u,w,v} := by
  intro K D E _ _ _ A C B i hi him f h hf hh he
  have eq (x : K) : f (i x) = h (i x) := DFunLike.congr_fun he x
  constructor
  · funext g
    obtain ⟨d,rfl⟩ := him.1 g
    obtain ⟨x,rfl⟩ := finiteValue_surjective A d
    rw [valueMap_finiteValue, valueMap_finiteValue, valueMap_finiteValue]
    exact congrArg (finiteValue B) (Units.ext (eq x))
  · ext z
    obtain ⟨d,rfl⟩ := him.2 z
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective d
    have hx : IsLocalRing.residue A x = residue A x := by
      rw [residue,dite_eq_left x.property]
    rw [hx,residueMap_residue,residueMap_residue,residueMap_residue,eq]

private abbrev sorts (K : Type u) (S : Type u) : S ⊕ K ⊕ K → ValuedSyntax.VFSort :=
  Sum.elim (fun _ => field) (Sum.elim (fun _ => group) (fun _ => residueField))

private abbrev diagSort (K S : Type u) :=
  tupleSort (L := signature false) (sorts K S) K field

private abbrev DTerm (K S : Type u) (s : ValuedSyntax.VFSort) :=
  Term (signature false) (context (L := signature false) (diagSort K S) []) s

private def coord {K S : Type u} (x : K) : DTerm K S field :=
  Term.var (L := signature false) (τ := context (L := signature false) (diagSort K S) []) (Sum.inl (Sum.inl x))

private def binary {K S : Type u} (op : FirstOrder.ringFunc 2) (x y : K) :
    DTerm K S field :=
  .app (ValuedSyntax.Func.vf op) ![coord x,coord y]


private def param {K S : Type u} (j : S ⊕ K ⊕ K) : DTerm K S (sorts K S j) :=
  Term.var (L := signature false) (τ := context (L := signature false) (diagSort K S) [])
    (Sum.inl (Sum.inr j))

private def params {K S : Type u} {E : Type v} [Field E] (B : ValuationSubring E)
    (e : S → E) (g : K → WithTop (Gamma B)) (r : K → Residue B) :
    Assignment (threeSorted B) (sorts K S)
  | .inl x => e x
  | .inr (.inl x) => g x
  | .inr (.inr x) => r x

set_option maxHeartbeats 800000 in
theorem diagramEmbedding : diagramEmbeddingType.{u,v,k} := by
  classical
  intro K E _ _ A B κ hk hK hs S e g r h
  let F (t : Finset K) := Subfield.closure ((S : Set K) ∪ (t : Set K))
  choose f hf hv hr using h
  let a (t : Finset K) (x : K) := if hx : x ∈ F t then f t ⟨x,hx⟩ else 0
  have act (t : Finset K) (x : F t) : a t x = f t x := dite_eq_left x.property
  have gen (t : Finset K) (x : K) (hx : x ∈ t) : x ∈ F t :=
    Subfield.subset_closure (Or.inr hx)
  have base (t : Finset K) (x : S) : a t x = e x := by
    let y : F t := ⟨x,Subfield.subset_closure (Or.inl x.property)⟩
    exact (act t y).trans (hf t y x rfl)
  have side (t : Finset K) (x : K) (hx : x ∈ t) :
      value B (a t x) = g x ∧ residue B (a t x) = r x := by
    rw [show a t x = f t ⟨x,gen t x hx⟩ from act t ⟨x,gen t x hx⟩]
    exact hr t _
  have small : HasCardinalLT (K ⊕ (↥S ⊕ K ⊕ K)) κ := by
    simp only [hasCardinalLT_sum_iff _ _ _ hk]
    exact ⟨hK,hK.of_injective Subtype.val Subtype.val_injective,hK,hK⟩
  let U : Ultrafilter (Finset K) := Ultrafilter.of atTop
  let c := params B (fun x : S => e x) g r
  obtain ⟨b,hb⟩ := saturatedTuple (M := threeSorted B) (s := field) (τ := sorts K S)
    hs small c U a
  let z : K → E := b
  have tr (P : (K → E) → Prop) (p : Formula (signature false) (diagSort K S))
      (hp : ∀ w : K → E, Holds (threeSorted B) p (tuple (threeSorted B) (sorts K S) field c w) ↔ P w)
      (he : ∀ᶠ t in U.toFilter, P (a t)) : P z :=
    (hp z).mp (hb p (he.mono fun t ht => (hp _).mpr ht))
  have extn (x : S) : z x = e x := by
    exact tr (fun w => w x = e x) (.eq (coord (x : K)) (param (.inl x)))
      (fun _ => Iff.rfl) (Eventually.of_forall fun t => base t x)
  have sides (x : K) : value B (z x) = g x ∧ residue B (z x) = r x := by
    constructor
    · exact tr (fun w => value B (w x) = g x)
        (.eq (.app ValuedSyntax.Func.val (fun _ => coord x)) (param (.inr (.inl x))))
        (fun _ => Iff.rfl) ((eventual_mem x).mono fun t ht => (side t x ht).1)
    · exact tr (fun w => residue B (w x) = r x)
        (.eq (.app ValuedSyntax.Func.res (fun _ => coord x)) (param (.inr (.inr x))))
        (fun _ => Iff.rfl) ((eventual_mem x).mono fun t ht => (side t x ht).2)
  have add (x y : K) : z (x+y) = z x + z y := by
    apply tr (fun w => w (x+y) = w x + w y) (.eq (coord (x+y)) (binary .add x y))
      (fun _ => Iff.rfl)
    filter_upwards [eventual_mem x,eventual_mem y] with t hx hy
    let X : F t := ⟨x,gen t x hx⟩
    let Y : F t := ⟨y,gen t y hy⟩
    exact (act t (X+Y)).trans ((map_add (f t) X Y).trans (congrArg₂ (· + ·) (act t X) (act t Y)).symm)
  have mul (x y : K) : z (x*y) = z x * z y := by
    apply tr (fun w => w (x*y) = w x * w y) (.eq (coord (x*y)) (binary .mul x y))
      (fun _ => Iff.rfl)
    filter_upwards [eventual_mem x,eventual_mem y] with t hx hy
    let X : F t := ⟨x,gen t x hx⟩
    let Y : F t := ⟨y,gen t y hy⟩
    exact (act t (X*Y)).trans ((map_mul (f t) X Y).trans (congrArg₂ (· * ·) (act t X) (act t Y)).symm)
  let φ : K →+* E := {
    toFun := z
    map_zero' := (extn 0).trans (map_zero e)
    map_one' := (extn 1).trans (map_one e)
    map_add' := add
    map_mul' := mul }
  refine ⟨φ,?_,extn,sides⟩
  intro x y
  let t : Finset K := {x,y}
  let X : F t := ⟨x,gen t x (by simp [t])⟩
  let Y : F t := ⟨y,gen t y (by simp [t])⟩
  refine (hv t X Y).trans ?_
  change Divides B (f t X) (f t Y) ↔ Divides B (z x) (z y)
  rw [divides_iff_value_le, divides_iff_value_le, (hr t X).1, (hr t Y).1,
    (sides x).1, (sides y).1]

/-- Read prescribed maps from their values on field representatives. -/
theorem prescribedMaps {K : Type u} {E : Type v} [Field K] [Field E]
    {A : ValuationSubring K} {B : ValuationSubring E} {f : K →+* E}
    (hf : IsValuedEmbedding A B f) (g : Gamma A → Gamma B)
    (r : Residue A →+* Residue B)
    (h : ∀ x, value B (f x) = (value A x).map g ∧ residue B (f x) = r (residue A x)) :
    valueMap hf = g ∧ residueMap hf = r := by
  constructor
  · funext d
    obtain ⟨x,rfl⟩ := finiteValue_surjective A d
    rw [valueMap_finiteValue]
    have hv := (h x).1
    rw [value, dite_eq_right (show f (x : K) ≠ 0 from (map_ne_zero_iff f f.injective).mpr x.ne_zero), value,
        dite_eq_right x.ne_zero] at hv
    rw [WithTop.map_coe] at hv
    have eq1 (h : f (x : K) ≠ 0) : Units.mk0 (f x) h = Units.map f.toMonoidHom x := Units.ext rfl
    have eq2 (h : (x : K) ≠ 0) : Units.mk0 (x : K) h = x := Units.ext rfl
    rw [eq1,eq2] at hv
    exact WithTop.coe_injective hv
  · ext d
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective d
    have hx : IsLocalRing.residue A x = residue A x := by
      rw [residue,dite_eq_left x.property]
    rw [hx,residueMap_residue,(h x).2]

/-- Compatibility on the base alone suffices when the extension is immediate. -/
theorem immediatePrescribed {K : Type u} {D : Type w} {E : Type v}
    [Field K] [Field D] [Field E] {A : ValuationSubring K} {C : ValuationSubring D}
    {B : ValuationSubring E} {i : K →+* D} (hi : IsValuedEmbedding A C i)
    (him : Immediate hi) {f : D →+* E} (hf : IsValuedEmbedding C B f)
    (g : Gamma C → Gamma B) (r : Residue C →+* Residue B)
    (hg : ∀ d, valueMap hf (valueMap hi d) = g (valueMap hi d))
    (hr : ∀ d, residueMap hf (residueMap hi d) = r (residueMap hi d)) :
    valueMap hf = g ∧ residueMap hf = r := by
  constructor
  · funext d
    obtain ⟨x,rfl⟩ := him.1 d
    exact hg x
  · ext d
    obtain ⟨x,rfl⟩ := him.2 d
    exact hr x

end JointFoundations.FND03.Valued
