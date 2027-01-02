import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentCopy
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCopyAgreement
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCopyQuotient
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCopyRestriction
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCopyTruth
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCopyInaccessible
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCopyAgreement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCopyInaccessible
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCopyQuotient
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCopyRestriction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCopyTruth
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Codes
universe u
namespace PC2D1.FND06.InternalDescentCopy
open InternalIteration InternalCuts InternalDescentDiagram Reflection ExtenderTruth.Codes
open private minimal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
variable {M : Type u} {E : M → M → Prop}

private theorem unique {f d a x y : M} (h : graphOn E f d)
    (p : graphValue E f a x) (q : graphValue E f a y) : x = y :=
  (h.1.2 a ((h.1.1 a).mpr ⟨x,p⟩)).unique p q

/-- Use internal Foundation on the failures in the hierarchy table.
This does not require external well-foundedness of E. -/
private theorem levelCover [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    {A r X : M} (tr : Core.transSet E A) (h : Level E (fun x => E x A) r X) :
    ∃ H, (∀ i, E i r → ∃ W, graphValue E H i W ∧ setIncl E i W) ∧
      graphValue E H r X ∧
      ∀ j U, graphValue E H j U → ∀ x, E x A →
        ∀ i W, E i j → graphValue E H i W → setIncl E x W → E x U := by
  obtain ⟨hr,_,ord,d,H,_,_,next,tab,top,equation⟩ := h
  have hit (i) (hi : E i r) : ∃ W, graphValue E H i W :=
    (tab.1.1 i).mp ((next i).mpr (.inl hi))
  let bad := fun i => ∃ W, graphValue E H i W ∧ ∃ z, E z i ∧ ¬ E z W
  have db : D E (fun s : Unit → M => bad (s ())) := by
    unfold bad
    repeat' first | apply graphC | apply D.mem | apply D.ex | apply D.and | apply D.neg
  have ok (i) (hi : E i r) : ¬ bad i := by
    intro fail
    obtain ⟨j,hj,⟨W,hw,z,hz,miss⟩,least⟩ :=
      minimal (t := E) (fun p hp => Z p (.inr hp)) r bad db ⟨i,hi,fail⟩
    have zr := ord.1 j hj z hz
    obtain ⟨V,hv⟩ := hit z zr
    exact miss ((equation j W hw z).mpr ⟨tr r hr z zr,z,V,hz,hv,
      fun y hy => Classical.byContradiction fun no =>
        least z hz zr ⟨V,hv,y,hy,no⟩⟩)
  refine ⟨H,?_,top,fun j U hu x hx i W lt hw sub =>
    (equation j U hu x).mpr ⟨hx,i,W,lt,hw,sub⟩⟩
  intro i hi
  obtain ⟨W,hw⟩ := hit i hi
  exact ⟨W,hw,fun z hz => Classical.byContradiction fun no => ok i hi ⟨W,hw,z,hz,no⟩⟩

theorem subsetsInLevel [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    {A r X : M} (tr : Core.transSet E A) (h : Level E (fun x => E x A) r X) :
    ∀ i, E i r → ∀ x, E x A → setIncl E x i → E x X := by
  obtain ⟨_,hit,top,rule⟩ := levelCover Z tr h
  intro i hi x hx sub
  obtain ⟨W,hw,inc⟩ := hit i hi
  exact rule _ _ top x hx i W hi hw fun z hz => inc _ (sub _ hz)

/-- Countable closure brings the tests and their two meeting
sequences into the supplier. -/
theorem ambientComplete {N o p k r g : M}
    (tr : Core.transSet E N) (cl : Closed E o N) (hr : E r N)
    (hg : E g N)
    (c : Complete E (fun x => E x N) o p k r g) :
    Complete E (fun _ => True) o p k r g := by
  rintro A _ ga sub ⟨f,b,_,_,hf,hb,meets⟩
  have inside (h x y : M) (hh : E h N) (val : graphValue E h x y) : E x N := by
    obtain ⟨z,hz,s,hs,t,_,pair⟩ := val
    exact tr s (tr z (tr h hh z hz) s ((pair s).mpr (.inl rfl))) x ((hs x).mpr (.inl rfl))
  have mem : E A N := by
    apply cl A
    refine ⟨ga,fun i X hx => ?_⟩
    obtain ⟨Y,_,hy,_,Z,hz,_⟩ := meets i ((ga.1.1 i).mpr ⟨X,hx⟩)
    rw [unique ga hx hy]
    exact inside g Y Z hg hz
  have lift (u) (hu : Into E u o r) := cl u ⟨hu.1, fun i x h => tr r hr x (hu.2 i x h)⟩
  obtain ⟨v,w,_,_,hv,hw,meet⟩ := c A mem ga sub ⟨f,b,lift f hf,lift b hb.1,hf,hb,meets⟩
  exact ⟨v,w,trivial,trivial,hv,hw,meet⟩

variable {o : M} {I : Machine E o}

theorem moveMembership {B P π x y a b : M} (h : Embedding E I B P π)
    (el : Instances E B P π) (hx : graphValue E π x a) (hy : graphValue E π y b) :
    E x y ↔ E a b := by
  have dom := h.1.1.1.1
  let s : Fin 2 → {z // E z B} := ![⟨x,(dom x).mpr ⟨a,hx⟩⟩,⟨y,(dom y).mpr ⟨b,hy⟩⟩]
  let t : Fin 2 → {z // E z P} := ![⟨a,h.1.2 _ _ hx⟩,⟨b,h.1.2 _ _ hy⟩]
  apply el 2 (Core.mem 0 1) s t
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem parentLe {t D i b k r g : M} (data : Data E I t D)
    (hi : E i o) (act : Active E t i b k r g) : Le E b i := by
  obtain ⟨a,l,s,h,_,_,_,_,_,⟨x,y,z,hx,hp,_⟩,le,_⟩ := data.rows i hi
  obtain ⟨w,u,v,hw,hq,_⟩ := act
  obtain rfl := unique data.tree hx hw
  exact (ChangeBase.pairUnique hp hq).1 ▸ le

/-- Comparison at a jump applies to all subsets of the critical
point, not only to its elements. The second comparison concerns
the subsets of its image in the two targets. -/
theorem compareParent [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    {t D i b k r g P σ γ B Y Z' O N P' s π : M}
    (data : Data E I t D) (hist : History E I t D i P σ)
    (hi : E i o) (hb : E b o) (act : Active E t i b k r g)
    (row : Row E D b γ B Y Z' O)
    (hn : graphValue E P i N) (hp : graphValue E P b P')
    (hs : graphValue E σ i s) (hπ : graphValue E σ b π)
    (tr : Core.transSet E B) (hk : E k B) :
    ∃ l, graphValue E π k l ∧ graphValue E s k l ∧
      (∀ x, E x B → setIncl E x k → ∀ y, graphValue E π x y ↔ graphValue E s x y) ∧
      (∀ x, setIncl E x l → (E x P' ↔ E x N)) := by
  have le := parentLe data hi act
  obtain ⟨tp,_,emb,_⟩ := hist.targets b γ B Y Z' O P' π le row hp hπ
  obtain ⟨l,hl⟩ := (emb.1.1.1.1 k).mp hk
  refine ⟨l,hl,?_⟩
  rcases le with jump | rfl
  · obtain ⟨a,c,r',g',_,_,_,_,_,active,_⟩ := data.rows b hb
    have lt := data.jumps i b k r g a c r' g' hi jump act active
    obtain ⟨β,A,C,U,J,ra⟩ : ∃ β A C U J, Row E D i β A C U J := by
      obtain ⟨_,_,_,_,β,A,C,U,J,_,_,h,_⟩ := data.rows i hi
      exact ⟨β,A,C,U,J,h⟩
    have tn := (hist.targets i β A C U J N s (.inr rfl) ra hn hs).1
    obtain ⟨_,_,_,hr,_⟩ := data.earlier b i a c r' g' b k r g γ B Y Z' O β A C U J
      hi jump active act row ra
    have rr : E r' B := hr.1
    obtain ⟨φ,hφ⟩ := (emb.1.1.1.1 r').mp rr
    obtain ⟨_,⟨R,hR,hR'⟩,X,hX,agree⟩ := hist.coherence b i a c r' g' γ B Y Z' O
      P' N π s φ jump (.inr rfl) active row hp hn hπ hs hφ
    have small := subsetsInLevel Z tr hX k lt
    have lt' := (moveMembership emb (inst _ _ _ emb) hl hφ).mp lt
    exact ⟨(agree k (small k hk (fun _ => id)) l).mp hl,
      fun x hx sub => agree x (small x hx sub),fun x sub =>
        ⟨fun h => tn R hR'.2.1 x (subsetsInLevel Z tp hR l lt' x h sub),
         fun h => tp R hR.2.1 x (subsetsInLevel Z tn hR' l lt' x h sub)⟩⟩
  · obtain ⟨_,_,gp,gs⟩ := hist.tables
    obtain rfl := unique gp hp hn
    obtain rfl := unique gs hπ hs
    exact ⟨hl,fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

section SeedTests
variable {N : M}

private abbrev RelN (E : M → M → Prop) (N : M) (x y : {x // E x N}) := E x.val y.val

private theorem coords (tr : Core.transSet E N) {x y z : M} (hz : E z N)
    (h : kuratowski E x y z) : E x N ∧ E y N := by
  obtain ⟨_,_,p,hp,hz'⟩ := h
  have pp := tr z hz p ((hz' p).mpr (.inr rfl))
  exact ⟨tr p pp x ((hp x).mpr (.inl rfl)),tr p pp y ((hp y).mpr (.inr rfl))⟩

private theorem inside (tr : Core.transSet E N) {x y f : M} (hf : E f N)
    (h : graphValue E f x y) : E x N ∧ E y N := by
  obtain ⟨z,hz,p⟩ := h
  exact coords tr (tr f hf z hz) p

private theorem twoAbs (tr : Core.transSet E N) (x y z : {x // E x N}) :
    twoSet (RelN E N) x y z ↔ twoSet E x.val y.val z.val := by
  constructor
  · intro h a
    constructor
    · intro ha
      exact ((h ⟨a,tr _ z.property _ ha⟩).mp ha).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (h x).mpr (.inl rfl)
      · exact (h y).mpr (.inr rfl)
  · exact fun h a => (h a.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

private theorem pairAbs (tr : Core.transSet E N) (x y z : {x // E x N}) :
    kuratowski (RelN E N) x y z ↔ kuratowski E x.val y.val z.val := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨_,(twoAbs tr _ _ _).mp ha,_,(twoAbs tr _ _ _).mp hb,(twoAbs tr _ _ _).mp h⟩
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨⟨a,tr _ z.property _ ((h a).mpr (.inl rfl))⟩,(twoAbs tr _ _ _).mpr ha,
      ⟨b,tr _ z.property _ ((h b).mpr (.inr rfl))⟩,(twoAbs tr _ _ _).mpr hb,
      (twoAbs tr _ _ _).mpr h⟩

private theorem valueAbs (tr : Core.transSet E N) (f x y : {x // E x N}) :
    graphValue (RelN E N) f x y ↔ graphValue E f.val x.val y.val := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨_,hz,(pairAbs tr _ _ _).mp h⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨⟨z,tr _ f.property _ hz⟩,hz,(pairAbs tr _ _ _).mpr h⟩

private theorem codeAbs (tr : Core.transSet E N) (p x y z : {x // E x N}) :
    Pair (RelN E N) p x y z ↔ Pair E p.val x.val y.val z.val := by
  constructor
  · rintro ⟨w,h,h'⟩
    exact ⟨_,(pairAbs tr _ _ _).mp h,(valueAbs tr _ _ _).mp h'⟩
  · rintro ⟨w,h,h'⟩
    exact ⟨⟨w,(inside tr p.property h').1⟩,(pairAbs tr _ _ _).mpr h,
      (valueAbs tr _ _ _).mpr h'⟩

private theorem atomAbs (tr : Core.transSet E N) {R : M → M → Prop}
    {T : {x // E x N} → {x // E x N} → Prop} (rel : ∀ x y, T x y ↔ R x.val y.val)
    (p k g f a h b : {x // E x N}) :
    Atom (RelN E N) p k g T f a h b ↔
    Atom E p.val k.val g.val R f.val a.val h.val b.val := by
  have rhs (i j : {x // E x N}) :
      (∃ x y, graphValue (RelN E N) f i x ∧ graphValue (RelN E N) h j y ∧ T x y) ↔
      ∃ x y, graphValue E f.val i.val x ∧ graphValue E h.val j.val y ∧ R x y := by
    constructor
    · rintro ⟨x,y,hx,hy,m⟩
      exact ⟨_,_,(valueAbs tr _ _ _).mp hx,(valueAbs tr _ _ _).mp hy,(rel x y).mp m⟩
    · rintro ⟨x,y,hx,hy,m⟩
      exact ⟨⟨x,(inside tr f.property hx).2⟩,⟨y,(inside tr h.property hy).2⟩,
        (valueAbs tr _ _ _).mpr hx,(valueAbs tr _ _ _).mpr hy,(rel _ _).mpr m⟩
  constructor
  · rintro ⟨X,Y,z,hg,hz,m,bin⟩
    refine ⟨_,_,_,(valueAbs tr _ _ _).mp hg,(codeAbs tr _ _ _ _).mp hz,m,?_⟩
    intro i j w hi hj hw
    have ⟨v,_,hv⟩ := hw
    let i' := (⟨i,tr _ k.property _ hi⟩ : {x // E x N})
    let j' := (⟨j,tr _ k.property _ hj⟩ : {x // E x N})
    let w' := (⟨w,(inside tr p.property hv).2⟩ : {x // E x N})
    exact (bin i' j' w' hi hj ((codeAbs tr _ _ _ _).mpr hw)).trans (rhs i' j')
  · rintro ⟨X,Y,z,hg,hz,m,bin⟩
    obtain ⟨hX,hY⟩ := inside tr g.property hg
    refine ⟨⟨X,hX⟩,⟨Y,hY⟩,⟨z,tr _ hY _ m⟩,(valueAbs tr _ _ _).mpr hg,
      (codeAbs tr _ _ _ _).mpr hz,m,?_⟩
    exact fun i j w hi hj hw =>
      (bin _ _ _ hi hj ((codeAbs tr _ _ _ _).mp hw)).trans (rhs i j).symm

private theorem atomDef [Nonempty M] (E : M → M → Prop)
    {α : Type} (p k g f a h b : α) :
    D E (fun s => Atom E (s p) (s k) (s g) E (s f) (s a) (s h) (s b)) := by
  unfold Atom Binary Pair
  repeat' first | apply graphD | apply pairD | apply D.mem | apply D.ex | apply D.all
                | apply D.and | apply D.imp | apply iffD

/-- Separation of the seed test uses only the fragment of the supplier.
The defining functions and coding graph have to be available there. -/
theorem seedSeparation [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    {p k g f a h r x : M} (frag : Fragment E (fun y => E y N) N k)
    (hp : E p N) (hg : E g N) (hf : E f N) (ha : E a N) (hh : E h N) (hr : E r N)
    (sub : setIncl E x r)
    (test : ∀ b, E b r → (E b x ↔ Atom E p k g E f b h a)) : E x N := by
  obtain ⟨tr,_,_,hk,_,sep⟩ := frag
  let T := {z // E z N}
  let : Nonempty T := ⟨⟨k,hk⟩⟩
  let pred := fun b : T => Atom (RelN E N) ⟨p,hp⟩ ⟨k,hk⟩ ⟨g,hg⟩ (RelN E N)
    ⟨f,hf⟩ b ⟨h,hh⟩ ⟨a,ha⟩
  have defn : D (RelN E N) (fun s : Unit → T => pred (s ())) :=
    (atomDef (RelN E N) (0 : Fin 7) 1 2 3 4 5 6).sub
      ![.inr ⟨p,hp⟩,.inr ⟨k,hk⟩,.inr ⟨g,hg⟩,.inr ⟨f,hf⟩,.inl (),.inr ⟨h,hh⟩,.inr ⟨a,ha⟩]
  obtain ⟨n,q,v,hq⟩ := one (P := pred) defn
  obtain ⟨d,hd⟩ := (separationSemantics (RelN E N) q).mp (sep n q) ⟨r,hr⟩ v
  have eq (b : T) : E b.val d.val ↔ E b.val r ∧ Atom E p k g E f b.val h a :=
    (hd b).trans (and_congr_right fun _ => (hq b).trans
      (atomAbs tr (T := RelN E N) (R := E) (fun _ _ => Iff.rfl) ⟨p,hp⟩ ⟨k,hk⟩ ⟨g,hg⟩ ⟨f,hf⟩ b ⟨h,hh⟩ ⟨a,ha⟩))
  have same : x = d.val := by
    apply (extensionalitySemantics E).mp (Z _ (.inr (.inl (.inl (by simp)))))
    intro b
    constructor
    · intro hbx
      have hbr := sub b hbx
      exact (eq ⟨b,tr _ hr b hbr⟩).mpr ⟨hbr,(test b hbr).mp hbx⟩
    · intro hbd
      obtain ⟨hbr,t⟩ := (eq ⟨b,tr _ d.property b hbd⟩).mp hbd
      exact (test b hbr).mpr t
  exact same.symm ▸ d.property

/-- Once a shared representative has been obtained, recover the subset
itself in the supplier. The same ordinal coding is used on both sides. -/
theorem recoverSubset [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    {p k g f a h r x W : M} (frag : Fragment E (fun y => E y N) N k)
    (hp : E p N) (hg : E g N) (hf : E f N) (ha : E a N) (hh : E h N) (hr : E r N)
    (sub : setIncl E x r)
    (names : ∀ b, E b r → Name E W f b b) (name : Name E W h a x)
    (atom : ∀ f a y, Name E W f a y → ∀ h b z, Name E W h b z →
      (y = z ↔ Atom E p k g Eq f a h b) ∧ (E y z ↔ Atom E p k g E f a h b)) :
    E x N :=
  seedSeparation Z frag hp hg hf ha hh hr sub
    (fun b hb => (atom _ _ _ (names b hb) _ _ _ name).2)

end SeedTests

section Transfer
open FirstOrder.Language
open private scheme schemeReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut

private noncomputable def universalScheme {n : ℕ} (p : BinaryForm (Fin n)) : Form Unit :=
  Formula.iAlls (Fin n)
    (Formula.relabel (fun i => i.elim (Sum.inl ()) Sum.inr) (scheme p))

private theorem universalReal [Nonempty M] (r : M → M → Prop)
    {n : ℕ} (p : BinaryForm (Fin n)) (a : M) :
    Core.truth r (universalScheme p) (fun _ => a) ↔
      ∀ v, SetTheory.collectsAt r p v a ∧ SetTheory.choosesAt r p v a := by
  let _ := Core.interpret r
  unfold universalScheme Core.truth
  rw [Formula.realize_iAlls]
  apply forall_congr'
  intro v
  rw [Formula.realize_relabel,← schemeReal]
  unfold Core.truth
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

/-- Quantify the parameters before transferring the scheme. Checking
only the assignments in the image would not give all instances. -/
theorem pushInstances {X Y : Type u} [Nonempty X] [Nonempty Y]
    {r : X → X → Prop} {s : Y → Y → Prop} {j : X → Y}
    (el : SetTheory.elementary r s j) {a : X} (h : CopyCut.Instances r a) :
    CopyCut.Instances s (j a) := by
  intro n p
  apply (universalReal s p (j a)).mp
  exact (ChangeBase.elementaryFinite el (universalScheme p) (fun _ => a)).mp
    ((universalReal r p a).mpr (h n p))

theorem embeddingFragment {A N k l σ : M} (tn : Core.transSet E N)
    (emb : Into E σ A N)
    (inst : Instances E A N σ) (hk : graphValue E σ k l)
    (src : Fragment E (fun x => E x A) A k) :
    Fragment E (fun x => E x N) N l := by
  obtain ⟨_,_,_,ka,schemeA,sepA⟩ := src
  have ln := emb.2 k l hk
  let X := {x // E x A}
  let Y := {x // E x N}
  let _ : Nonempty X := ⟨⟨k,ka⟩⟩
  let _ : Nonempty Y := ⟨⟨l,ln⟩⟩
  have total (x : X) : ∃ y : Y, graphValue E σ x.val y.val := by
    obtain ⟨y,hy⟩ := (emb.1.1.1 _).mp x.property
    exact ⟨⟨y,emb.2 _ _ hy⟩,hy⟩
  choose j hj using total
  have el : SetTheory.elementary (RelN E A) (RelN E N) j :=
    fun {n} p s => inst n p s (j ∘ s) (fun i => hj _)
  have eq : j ⟨k,ka⟩ = ⟨l,ln⟩ := Subtype.ext (unique emb.1 (hj _) hk)
  refine ⟨tn,fun _ _ _ h _ => h,fun _ _ _ _ _ h _ => h,ln,?_,?_⟩
  · exact eq ▸ pushInstances el (a := ⟨k,ka⟩) schemeA
  · intro n p
    have e := (ChangeBase.elementaryFinite el (Core.separation p) default).mp (sepA n p)
    rwa [Subsingleton.elim (j ∘ (default : Empty → X)) default] at e

theorem moveFragment {A N k l σ : M} (t : Target E I A N σ)
    (inst : Instances E A N σ) (hk : graphValue E σ k l)
    (src : Fragment E (fun x => E x A) A k) :
    Fragment E (fun x => E x N) N l :=
  embeddingFragment t.1 t.2.2.1.1 inst hk src

end Transfer

/-- Input to the target ultrapower calculation. -/
structure Compared (E : M → M → Prop) {o : M} (I : Machine E o)
    (A B k r g N P s π l φ F : M) : Prop where
  supplier : Target E I A N s
  parent : Target E I B P π
  critical : graphValue E s k l ∧ graphValue E π k l
  support : graphValue E s r φ
  extender : graphValue E s g F
  less : E l φ
  first : Fragment E (fun x => E x N) N l
  second : Fragment E (fun x => E x P) P l
  shared : ∀ x, setIncl E x l → (E x N ↔ E x P)
  maps : ∀ x, E x B → setIncl E x k → ∀ y, graphValue E π x y ↔ graphValue E s x y

theorem prepareCopy [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    {t D i j b k r g P σ β A C U J γ B Y Z' O d Q G X M' N P' s π : M}
    (data : Data E I t D) (hist : History E I t D i P σ)
    (hi : E i o) (hj : Next E i j) (act : Active E t i b k r g)
    (ra : Row E D i β A C U J) (rb : Row E D b γ B Y Z' O)
    (rq : Row E D j d Q G X M')
    (hn : graphValue E P i N) (hp : graphValue E P b P')
    (hs : graphValue E σ i s) (hπ : graphValue E σ b π) :
    StepData E I k r g β A B d Q C U J ∧
      ∃ l φ F, Compared E I A B k r g N P' s π l φ F := by
  have step := data.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hj act ra rb rq
  have le := parentLe data hi act
  have hb : E b o := le.elim
    ((omegaOrder E (fun p h => Z p (.inr h)) o ho).1 i hi b) (fun h => h.symm ▸ hi)
  obtain ⟨l,hl,hsl,agree,share⟩ := compareParent Z inst data hist hi hb act rb hn hp hs hπ
    step.parent.1 step.legal.2.2.2.1
  have left := hist.targets _ _ _ _ _ _ _ _ (.inr rfl) ra hn hs
  have right := hist.targets _ _ _ _ _ _ _ _ le rb hp hπ
  have em := left.2.2.1
  have el := inst _ _ _ em
  obtain ⟨φ,hφ⟩ := (em.1.1.1.1 r).mp step.margin.2.1
  obtain ⟨F,hF⟩ := (em.1.1.1.1 g).mp step.margin.1
  exact ⟨step,l,φ,F,left,right,⟨hsl,hl⟩,hφ,hF,
    (moveMembership em el hsl hφ).mp step.legal.2.2.2.2.1,
    moveFragment left el hsl step.supplier,
    moveFragment right (inst _ _ _ right.2.2.1) hl step.parent,
    fun x hx => (share x hx).symm,agree⟩

private def constantFormula : TupleForm 3 :=
  Core.ball 0 (Core.eval (some 1) none (some 2))

private theorem constantReal [Nonempty M] (r : M → M → Prop) (k f x : M) :
    Core.truth r constantFormula ![k,f,x] ↔ ∀ i, r i k → graphValue r f i x := by
  let _ := Core.interpret r
  unfold Core.truth constantFormula Core.ball
  rw [univClause]
  apply forall_congr'
  intro i
  rw [FirstOrder.Language.Formula.realize_imp]
  exact imp_congr_right fun _ =>
    (graphFormulas r (fun j : Option (Fin 3) => j.elim i ![k,f,x]) (some 1) none (some 2)).2.1

theorem moveConstant {B P π k l f h x z : M} (tb : Core.transSet E B) (tp : Core.transSet E P)
    (em : Embedding E I B P π) (el : Instances E B P π)
    (hk : graphValue E π k l) (hf : graphValue E π f h) (hx : graphValue E π x z)
    (c : ∀ i, E i k → graphValue E f i x) : ∀ i, E i l → graphValue E h i z := by
  let X := {x // E x B}
  let Y := {x // E x P}
  have dom := em.1.1.1.1
  have ran := em.1.2
  let a : X := ⟨k,(dom _).mpr ⟨l,hk⟩⟩
  let b : X := ⟨f,(dom _).mpr ⟨h,hf⟩⟩
  let d : X := ⟨x,(dom _).mpr ⟨z,hx⟩⟩
  let a' : Y := ⟨l,ran _ _ hk⟩
  let b' : Y := ⟨h,ran _ _ hf⟩
  let d' : Y := ⟨z,ran _ _ hx⟩
  let _ : Nonempty X := ⟨a⟩
  let _ : Nonempty Y := ⟨a'⟩
  have move := el 3 constantFormula ![a,b,d] ![a',b',d'] (by
    intro i
    fin_cases i
    · exact hk
    · exact hf
    · exact hx)
  have before := (constantReal (RelN E B) a b d).mpr
    (fun i hi => (valueAbs tb b i d).mpr (c i.val hi))
  have after := (constantReal (RelN E P) a' b' d').mp (move.mp before)
  intro i hi
  let i' : Y := ⟨i,tp _ a'.property _ hi⟩
  exact (valueAbs tp b' i' d').mp (after i' hi)

private theorem nameFunction {B k r g C f a y : M}
    (collapse : InternalIteration.Collapse E B k r g C) (name : Name E C f a y) :
    E f B := by
  obtain ⟨_,_,_,_,domain,tab,_⟩ := collapse
  obtain ⟨z,hz,val⟩ := name
  obtain ⟨u,b,rep,code⟩ := (domain z).mp ((tab.1.1 z).mpr ⟨y,val⟩)
  exact (ChangeBase.pairUnique code hz).1 ▸ rep.1

/-- The equation on all representatives implies the equation on
constant names, even when the critical point moves. -/
theorem squareOfNames {A B k r g β d Q C U J N P s π l φ F W S L K : M}
    (step : StepData E I k r g β A B d Q C U J)
    (comp : Compared E I A B k r g N P s π l φ F)
    (el : Instances E B P π)
    (lower : Embedding E I P S L) (copyMap : Embedding E I U S K)
    (constants : ∀ x y, graphValue E L x y ↔ E x P ∧
      ∃ f, Name E W f l y ∧ ∀ i, E i l → graphValue E f i x)
    (names : ∀ f a x h b, Name E C f a x → graphValue E π f h →
      graphValue E s a b → ∃ y, Name E W h b y ∧ graphValue E K x y) :
    Square E I B P C U J W S L π s K := by
  refine ⟨lower,copyMap,names,?_⟩
  intro x y z _ jx px
  obtain ⟨_,f,hf,hc⟩ := (step.constants x y).mp jx
  have em := comp.parent.2.2.1
  obtain ⟨h,ph⟩ := (em.1.1.1.1 f).mp (nameFunction step.quotient hf)
  obtain ⟨w,hw,kw⟩ := names _ _ _ _ _ hf ph comp.critical.1
  exact ⟨w,kw,(constants _ _).mpr ⟨em.1.2 _ _ px,h,hw,
    moveConstant step.parent.1 comp.parent.1 em el comp.critical.2 ph px hc⟩⟩


/- A single first-order formula valid in every membership structure.
This uniformity allows transfer between two different set models. -/
namespace Uniform
open FirstOrder.Language
variable {α : Type}
def Express (P : ∀ X : Type u, (X → X → Prop) → (α → X) → Prop) :=
  ∃ p : Form α, ∀ (X : Type u) [Nonempty X] (r : X → X → Prop) (s : α → X),
    Core.truth r p s ↔ P X r s

variable {P Q : ∀ X : Type u, (X → X → Prop) → (α → X) → Prop}

theorem conj (h : Express P) (j : Express Q) :
    Express (fun X r s => P X r s ∧ Q X r s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  refine ⟨p ⊓ q, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  exact Formula.realize_inf.trans (and_congr (hp X r s) (hq X r s))

theorem neg (h : Express P) : Express (fun X r s => ¬ P X r s) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.not, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  exact Formula.realize_not.trans (not_congr (hp X r s))

theorem imp (h : Express P) (j : Express Q) :
    Express (fun X r s => P X r s → Q X r s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  refine ⟨p.imp q, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  exact Formula.realize_imp.trans (imp_congr (hp X r s) (hq X r s))

theorem equiv (h : Express P) (j : Express Q) :
    Express (fun X r s => P X r s ↔ Q X r s) := by
  obtain ⟨p,hp⟩ := conj (imp h j) (imp j h)
  exact ⟨p,fun X _ r s => (hp X r s).trans iff_iff_implies_and_implies.symm⟩

theorem disj (h : Express P) (j : Express Q) :
    Express (fun X r s => P X r s ∨ Q X r s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  refine ⟨p ⊔ q, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  exact Formula.realize_sup.trans (or_congr (hp X r s) (hq X r s))

variable {R : ∀ X : Type u, (X → X → Prop) → (α → X) → X → Prop}
theorem all (h : Express (fun X r (s : Option α → X) => R X r (s ∘ some) (s none))) :
    Express (fun X r s => ∀ x, R X r s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Core.univ p, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  unfold Core.truth; rw [univClause]; exact forall_congr' fun x => hp X r (fun j => j.elim x s)

theorem ex (h : Express (fun X r (s : Option α → X) => R X r (s ∘ some) (s none))) :
    Express (fun X r s => ∃ x, R X r s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Core.exist p, fun X _ r s => ?_⟩
  let _ := Core.interpret r
  unfold Core.truth; rw [existClause]; exact exists_congr fun x => hp X r (fun j => j.elim x s)

theorem mem (x y : α) : Express.{u} (fun _ r s => r (s x) (s y)) :=
  ⟨Core.mem x y,fun _ _ _ _ => Iff.rfl⟩
theorem eqn (x y : α) : Express.{u} (fun _ _ s => s x = s y) :=
  ⟨Core.eq x y,fun _ _ _ _ => Iff.rfl⟩
theorem val (f x y : α) : Express.{u} (fun _ r s => graphValue r (s f) (s x) (s y)) :=
  ⟨Core.eval f x y,fun _ _ r s => (graphFormulas r s f x y).2.1⟩
theorem fn (f d : α) : Express.{u} (fun _ r s => graphOn r (s f) (s d)) :=
  ⟨Core.functionGraph f d,fun _ _ r s => (graphFormulas r s f d d).2.2.1⟩
theorem ord (a : α) : Express.{u} (fun _ r s => isOrdSet r (s a)) :=
  ⟨Core.ordinal a,fun _ _ r s => (ordinalRealize r s a).2.1⟩
theorem into (f d a : α) : Express.{u} (fun _ r s => Into r (s f) (s d) (s a)) :=
  ⟨Absolute.seqForm a d f,fun _ _ _ s => Absolute.seqSpec s a d f⟩

theorem inac (o a : α) :
    Express.{u} (fun _ r s => Inaccessible r (fun _ => True) (s o) (s a)) := by
  unfold Inaccessible setIncl
  simp only [true_and,true_implies]
  repeat' first | apply ord | apply into | apply fn | apply val | apply mem | apply eqn
                | apply ex | apply neg | apply imp | apply all | apply conj
end Uniform

section Transport
variable {A N s : M}

private theorem down (tr : Core.transSet E A) :
    Absolute.Down E {x | E x A} := fun x y h hy => tr y hy x h

private theorem nextDown {x y : {a // E a A}} (h : Next E x.val y.val) :
    Next (RelN E A) x y :=
  fun z => (h z.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)

private def NaturalDomain (E : M → M → Prop) (o : M) :=
  Omega.leastInductive E o ∧
  ∀ n, E n o → Zero E n ∨ ∃ i, E i o ∧ Next E i n

private theorem naturalFormula (a : Fin 1) :
    Uniform.Express.{u} (fun _ r v => NaturalDomain r (v a)) := by
  unfold NaturalDomain InternalIteration.Zero Next
  apply Uniform.conj
  · exact ⟨omegaForm a,fun _ _ _ v => Absolute.omegaReal v a⟩
  repeat' first | apply Uniform.mem | apply Uniform.eqn | apply Uniform.neg | apply Uniform.imp
                | apply Uniform.conj | apply Uniform.disj | apply Uniform.equiv
                | apply Uniform.all | apply Uniform.ex

private theorem naturalDown [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (ho : Omega.leastInductive E o) (ha : E o A) :
    NaturalDomain (RelN E A) ⟨o,ha⟩ := by
  obtain ⟨z,hz,empty⟩ := ho.1.1
  refine ⟨⟨⟨⟨⟨z,tr o ha z hz⟩,hz,fun t => empty t.val⟩,?_⟩,?_⟩,?_⟩
  · intro n hn
    obtain ⟨i,hi,h⟩ := ho.1.2 n.val hn
    exact ⟨⟨i,tr _ ha _ hi⟩,hi,nextDown h⟩
  · rintro b ⟨⟨y,hy,h⟩,step⟩
    have ind : Omega.inductiveSet E b.val := by
      refine ⟨⟨y.val,hy,Absolute.voidUp (down tr) (z := y) h⟩,?_⟩
      intro x hx
      let t : {x // E x A} := ⟨x,tr _ b.property _ hx⟩
      obtain ⟨w,hw,hs⟩ := step t hx
      exact ⟨w.val,hw,Absolute.nextUp (down tr) (i := t) (j := w) hs⟩
    exact fun n hn => ho.2 _ ind n.val hn
  · intro n hn
    rcases ((omegaOrder E Z o ho).2 n.val hn).2.2.1 with h|⟨i,hi,h⟩
    · exact .inl (fun t => h t.val)
    · exact .inr ⟨⟨i,tr _ ha _ hi⟩,hi,nextDown h⟩

theorem fixesOmega [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (ta : Core.transSet E A) (tn : Core.transSet E N) (ha : E o A)
    (em : Embedding E I A N s) (el : Instances E A N s) : graphValue E s o o := by
  obtain ⟨w,hw⟩ := (em.1.1.1.1 _).mp ha
  let a : {x // E x A} := ⟨o,ha⟩
  let b : {x // E x N} := ⟨w,em.1.2 _ _ hw⟩
  let _ : Nonempty {x // E x A} := ⟨a⟩
  let _ : Nonempty {x // E x N} := ⟨b⟩
  obtain ⟨p,hp⟩ := naturalFormula.{u} 0
  have h := el 1 p (fun _ => a) (fun _ => b) (fun _ => hw)
  have nat : NaturalDomain (RelN E N) b :=
    (hp _ (RelN E N) (fun _ => b)).mp
      (h.mp ((hp _ (RelN E A) (fun _ => a)).mpr (naturalDown Z ta ho ha)))
  have least : Omega.leastInductive E w :=
    Absolute.omegaUp Z (down tn) (o := b) nat.1 nat.2
  have e : w = o := (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl))) w o
    (fun i => ⟨least.2 o ho.1 i,ho.2 w least.1 i⟩)
  rwa [e] at hw

private theorem ordinalAbs [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (a : {x // E x A}) : isOrdSet (RelN E A) a ↔ isOrdSet E a.val := by
  constructor
  · intro h
    have up (b : {x // E x A}) (t : Core.transSet (RelN E A) b) :
        Core.transSet E b.val := by
      intro x hx y hy
      have xa := tr _ b.property _ hx
      exact t ⟨x,xa⟩ hx ⟨y,tr _ xa _ hy⟩ hy
    apply ordOfTransitiveMembers Z (up a h.1)
    intro x hx
    exact up ⟨x,tr _ a.property _ hx⟩ (ordMember h hx).1
  · rintro ⟨t,wf,irr,total,trans⟩
    refine ⟨fun x hx y hy => t _ hx _ hy,?_,fun x => irr x.val,
      fun x hx y hy => (total _ hx _ hy).imp Subtype.ext id,
      fun x hx y hy z hz => trans _ hx _ hy _ hz⟩
    rintro b sub ⟨x,hx⟩
    obtain ⟨z,hz,min⟩ := wf b.val (fun y hy => sub ⟨y,tr _ b.property _ hy⟩ hy) ⟨x.val,hx⟩
    exact ⟨⟨z,tr _ b.property _ hz⟩,hz,fun y => min y.val⟩

private theorem subAbs (tr : Core.transSet E A) (x y : {x // E x A}) :
    setIncl (RelN E A) x y ↔ setIncl E x.val y.val :=
  ⟨fun h z hz => h ⟨z,tr _ x.property _ hz⟩ hz,fun h z => h z.val⟩

private theorem inacAbs [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (w a : {x // E x A}) :
    Inaccessible (RelN E A) (fun _ => True) w a ↔
      Inaccessible E (fun x => E x A) w.val a.val := by
  refine and_congr (ordinalAbs Z tr a) (and_congr Iff.rfl (and_congr ?_ ?_))
  · constructor
    · intro h d f hd hf hi
      let d' := (⟨d,tr _ a.property _ hd⟩ : {x // E x A})
      let f' := (⟨f,hf⟩ : {x // E x A})
      obtain ⟨b,hb,t⟩ := h d' f' hd trivial ((Absolute.finiteIff (down tr) a d' f').mpr hi)
      exact ⟨b.val,hb,(Absolute.finiteIff (down tr) b d' f').mp t⟩
    · intro h d f hd _ hi
      obtain ⟨b,hb,t⟩ := h d.val f.val hd f.property ((Absolute.finiteIff (down tr) a d f).mp hi)
      let b' := (⟨b,tr _ a.property _ hb⟩ : {x // E x A})
      exact ⟨b',hb,(Absolute.finiteIff (down tr) b' d f).mpr t⟩
  · constructor
    · rintro h d hd ⟨f,hf,g,sub,inj⟩
      let d' := (⟨d,tr _ a.property _ hd⟩ : {x // E x A})
      let f' := (⟨f,hf⟩ : {x // E x A})
      exact h d' hd ⟨f',trivial,(Absolute.graphIff (down tr) f' a).mpr g,
        fun i y hy => (subAbs tr y d').mpr (sub _ _ ((valueAbs tr f' i y).mp hy)),
        fun i j y hi hj => Subtype.ext (inj _ _ _ ((valueAbs tr f' i y).mp hi)
          ((valueAbs tr f' j y).mp hj))⟩
    · rintro h d hd ⟨f,_,g,sub,inj⟩
      apply h d.val hd
      refine ⟨f.val,f.property,(Absolute.graphIff (down tr) f a).mp g,?_,?_⟩
      · intro i y v
        obtain ⟨hi,hy⟩ := inside tr f.property v
        exact (subAbs tr ⟨y,hy⟩ d).mp
          (sub ⟨i,hi⟩ _ ((valueAbs tr f ⟨i,hi⟩ ⟨y,hy⟩).mpr v))
      · intro i j y v u
        obtain ⟨hi,hy⟩ := inside tr f.property v
        have hj := (inside tr f.property u).1
        exact congrArg Subtype.val (inj ⟨i,hi⟩ ⟨j,hj⟩ ⟨y,hy⟩
          ((valueAbs tr _ _ _).mpr v) ((valueAbs tr _ _ _).mpr u))

theorem moveInaccessible [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s) {r φ : M}
    (hr : graphValue E s r φ) (h : Inaccessible E (fun x => E x A) o r) :
    Inaccessible E (fun x => E x N) o φ := by
  have ra := (em.1.1.1.1 r).mpr ⟨φ,hr⟩
  have oa := ta r ra o h.2.1
  have fix := fixesOmega Z ho ta tn oa em el
  let a : {x // E x A} := ⟨o,oa⟩
  let b : {x // E x A} := ⟨r,ra⟩
  let c : {x // E x N} := ⟨o,em.1.2 _ _ fix⟩
  let d : {x // E x N} := ⟨φ,em.1.2 _ _ hr⟩
  let _ : Nonempty {x // E x A} := ⟨a⟩
  let _ : Nonempty {x // E x N} := ⟨c⟩
  obtain ⟨p,hp⟩ := Uniform.inac.{u} (0 : Fin 2) 1
  have e := el 2 p ![a,b] ![c,d] (by intro i; fin_cases i; exact fix; exact hr)
  exact (inacAbs Z tn c d).mp ((hp _ (RelN E N) ![c,d]).mp
    (e.mp ((hp _ (RelN E A) ![a,b]).mpr ((inacAbs Z ta a b).mpr h))))
end Transport

namespace Uniform
variable {α : Type}

theorem pair (p x y z : α) : Express.{u} (fun _ r s => Pair r (s p) (s x) (s y) (s z)) := by
  unfold Pair
  apply ex
  apply conj
  · exact ⟨Core.pair (some x) (some y) none,
      fun _ _ r s => (graphFormulas r s (some x) (some y) none).1⟩
  · apply val

theorem before (x y b c : α) :
    Express.{u} (fun _ r s => PreExtender.PairBefore r (s x) (s y) (s b) (s c)) := by
  unfold PreExtender.PairBefore PreExtender.Maximum
  repeat' first | apply mem | apply eqn | apply disj | apply conj | apply ex

theorem coding (p a : α) : Express.{u} (fun _ r s => Coding r (s p) (s a)) := by
  unfold Coding ExistsUnique
  repeat' first | apply ord | apply pair | apply before | apply mem | apply eqn
                | apply conj | apply equiv | apply imp | apply ex | apply all

theorem fold (p a f n c : α) :
    Express.{u} (fun _ r s => Fold r (s p) (s a) (s f) (s n) (s c)) := by
  unfold Fold InternalIteration.Zero Next
  repeat' first | apply into | apply pair | apply val | apply mem | apply eqn | apply neg
                | apply conj | apply equiv | apply disj | apply imp | apply ex | apply all

theorem complete (o p k a g : α) : Express.{u} (fun _ r s =>
    Complete r (fun _ => True) (s o) (s p) (s k) (s a) (s g)) := by
  unfold Complete Meets setIncl
  simp only [true_and,true_implies]
  repeat' first | apply fold | apply into | apply fn | apply val | apply mem
                | apply conj | apply imp | apply ex | apply all
end Uniform

section CodingTransfer
variable {A : M}
private theorem maxAbs (x y z : {t // E t A}) :
    PreExtender.Maximum (RelN E A) x y z ↔ PreExtender.Maximum E x.val y.val z.val := by
  simp only [PreExtender.Maximum,Subtype.ext_iff,RelN]

private theorem maxInside (x y : {t // E t A}) (z : M)
    (h : PreExtender.Maximum E x.val y.val z) : E z A := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact x.property
  · exact y.property

private theorem beforeAbs (x y b c : {t // E t A}) :
    PreExtender.PairBefore (RelN E A) x y b c ↔
      PreExtender.PairBefore E x.val y.val b.val c.val := by
  unfold PreExtender.PairBefore
  simp only [maxAbs,Subtype.ext_iff,RelN]
  constructor
  · rintro ⟨s,t,h⟩
    exact ⟨s.val,t.val,h⟩
  · rintro ⟨s,t,hs,ht,h⟩
    exact ⟨⟨s,maxInside x y _ hs⟩,⟨t,maxInside b c _ ht⟩,hs,ht,h⟩

private theorem codeInside (tr : Core.transSet E A) {p x y z : M}
    (hp : E p A) (h : Pair E p x y z) : E z A := by
  obtain ⟨_,_,v⟩ := h
  exact (inside tr hp v).2

private theorem codingAbs [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (p a : {x // E x A}) :
    Coding (RelN E A) p a ↔ Coding E p.val a.val := by
  let lift (x : M) (hx : E x a.val) : {x // E x A} := ⟨x,tr _ a.property _ hx⟩
  constructor
  · rintro ⟨ord,total,onto,below,compare⟩
    refine ⟨(ordinalAbs Z tr a).mp ord,?_,?_,?_,?_⟩
    · intro x y hx hy
      obtain ⟨z,hz,u⟩ := total (lift x hx) (lift y hy) hx hy
      refine ⟨z.val,(codeAbs tr _ _ _ _).mp hz,fun d hd => ?_⟩
      exact congrArg Subtype.val (u ⟨d,codeInside tr p.property hd⟩
        ((codeAbs tr _ _ _ _).mpr hd))
    · intro z hz
      obtain ⟨x,y,hx,hy,h⟩ := onto (lift z hz) hz
      exact ⟨x.val,y.val,hx,hy,(codeAbs tr _ _ _ _).mp h⟩
    · intro x y z hx hy h
      exact below (lift x hx) (lift y hy) ⟨z,codeInside tr p.property h⟩ hx hy
        ((codeAbs tr _ _ _ _).mpr h)
    · intro x y z b c d hx hy hb hc h g
      let z' := lift z (below (lift x hx) (lift y hy) ⟨z,codeInside tr p.property h⟩ hx hy
        ((codeAbs tr _ _ _ _).mpr h))
      let d' := lift d (below (lift b hb) (lift c hc) ⟨d,codeInside tr p.property g⟩ hb hc
        ((codeAbs tr _ _ _ _).mpr g))
      obtain ⟨e,m⟩ := compare (lift x hx) (lift y hy) z' (lift b hb) (lift c hc) d' hx hy hb hc
        ((codeAbs tr _ _ _ _).mpr h) ((codeAbs tr _ _ _ _).mpr g)
      exact ⟨Subtype.ext_iff.symm.trans (e.trans (and_congr Subtype.ext_iff Subtype.ext_iff)),
        m.trans (beforeAbs _ _ _ _)⟩
  · rintro ⟨ord,total,onto,below,compare⟩
    refine ⟨(ordinalAbs Z tr a).mpr ord,?_,?_,?_,?_⟩
    · intro x y hx hy
      obtain ⟨z,hz,u⟩ := total _ _ hx hy
      exact ⟨lift z (below _ _ _ hx hy hz),(codeAbs tr _ _ _ _).mpr hz,
        fun d hd => Subtype.ext (u _ ((codeAbs tr _ _ _ _).mp hd))⟩
    · intro z hz
      obtain ⟨x,y,hx,hy,h⟩ := onto _ hz
      exact ⟨lift x hx,lift y hy,hx,hy,(codeAbs tr _ _ _ _).mpr h⟩
    · exact fun x y z hx hy h => below _ _ _ hx hy ((codeAbs tr _ _ _ _).mp h)
    · intro x y z b c d hx hy hb hc h g
      obtain ⟨e,m⟩ := compare _ _ _ _ _ _ hx hy hb hc
        ((codeAbs tr _ _ _ _).mp h) ((codeAbs tr _ _ _ _).mp g)
      exact ⟨Subtype.ext_iff.trans (e.trans (and_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)),
        m.trans (beforeAbs _ _ _ _).symm⟩

private theorem zeroAbs (tr : Core.transSet E A) (x : {x // E x A}) :
    InternalIteration.Zero (RelN E A) x ↔ InternalIteration.Zero E x.val :=
  ⟨fun h => Absolute.voidUp (down tr) (z := x) h,fun h y => h y.val⟩

private theorem foldAbs (tr : Core.transSet E A) (p a f n c : {x // E x A}) :
    Fold (RelN E A) p a f n c ↔ Fold E p.val a.val f.val n.val c.val := by
  refine and_congr (Absolute.finiteIff (down tr) a n c) ?_
  constructor
  · intro h i hi
    let i' : {t // E t A} := ⟨i,tr _ n.property _ hi⟩
    obtain ⟨x,y,v,w,init,step⟩ := h i' hi
    refine ⟨x.val,y.val,(valueAbs tr _ _ _).mp v,(valueAbs tr _ _ _).mp w,
      fun hz => congrArg Subtype.val (init ((zeroAbs tr i').mpr hz)),?_⟩
    intro j hj
    let j' : {t // E t A} := ⟨j,tr i i'.property _ ((hj j).mpr (.inr rfl))⟩
    obtain ⟨z,hz,pair⟩ := step j' (nextDown hj)
    exact ⟨z.val,(valueAbs tr _ _ _).mp hz,(codeAbs tr _ _ _ _).mp pair⟩
  · intro h i hi
    obtain ⟨x,y,v,w,init,step⟩ := h i.val hi
    let x' : {t // E t A} := ⟨x,(inside tr f.property v).2⟩
    let y' : {t // E t A} := ⟨y,(inside tr c.property w).2⟩
    refine ⟨x',y',(valueAbs tr _ _ _).mpr v,(valueAbs tr _ _ _).mpr w,
      fun hz => Subtype.ext (init ((zeroAbs tr i).mp hz)),?_⟩
    intro j hj
    obtain ⟨z,hz,pair⟩ := step j.val (Absolute.nextUp (down tr) (i := j) (j := i) hj)
    exact ⟨⟨z,(inside tr c.property hz).2⟩,(valueAbs tr _ _ _).mpr hz,
      (codeAbs tr _ _ _ _).mpr pair⟩

private theorem meetsAbs (tr : Core.transSet E A) (w p a t : {x // E x A})
    {R : M → M → Prop} {R' : {x // E x A} → {x // E x A} → Prop}
    (rel : ∀ x y, R' x y ↔ R x.val y.val) :
    Meets (RelN E A) (fun _ => True) w p a t R' ↔
      Meets E (fun x => E x A) w.val p.val a.val t.val R := by
  constructor
  · rintro ⟨f,c,_,_,hf,hc,m⟩
    refine ⟨f.val,c.val,f.property,c.property,(Absolute.finiteIff (down tr) a w f).mp hf,
      (foldAbs tr _ _ _ _ _).mp hc,?_⟩
    intro i hi
    obtain ⟨x,y,v,u,h⟩ := m ⟨i,tr _ w.property _ hi⟩ hi
    exact ⟨_,_,(valueAbs tr _ _ _).mp v,(valueAbs tr _ _ _).mp u,(rel x y).mp h⟩
  · rintro ⟨f,c,hf,hc,g,b,m⟩
    refine ⟨⟨f,hf⟩,⟨c,hc⟩,trivial,trivial,(Absolute.finiteIff (down tr) a w ⟨f,hf⟩).mpr g,
      (foldAbs tr _ _ _ _ _).mpr b,?_⟩
    intro i hi
    obtain ⟨x,y,v,u,h⟩ := m i.val hi
    exact ⟨⟨x,(inside tr t.property v).2⟩,⟨y,(inside tr hc u).2⟩,
      (valueAbs tr _ _ _).mpr v,(valueAbs tr _ _ _).mpr u,(rel _ _).mpr h⟩

private theorem completeAbs (tr : Core.transSet E A) (w p k r g : {x // E x A}) :
    Complete (RelN E A) (fun _ => True) w p k r g ↔
      Complete E (fun x => E x A) w.val p.val k.val r.val g.val := by
  have hit (x y : {x // E x A}) :
      (∃ z, graphValue (RelN E A) g x z ∧ RelN E A y z) ↔
      ∃ z, graphValue E g.val x.val z ∧ E y.val z := by
    constructor
    · rintro ⟨z,hz,m⟩
      exact ⟨_,(valueAbs tr _ _ _).mp hz,m⟩
    · rintro ⟨z,hz,m⟩
      exact ⟨⟨z,(inside tr g.property hz).2⟩,(valueAbs tr _ _ _).mpr hz,m⟩
  constructor
  · intro h t ht gt sub meet
    let t' : {x // E x A} := ⟨t,ht⟩
    apply (meetsAbs tr w p k t' (R := fun x y => E y x)
      (R' := fun x y => RelN E A y x) (fun _ _ => Iff.rfl)).mp
    exact h t' trivial ((Absolute.graphIff (down tr) t' w).mpr gt)
      (fun i x v => (subAbs tr x k).mpr (sub _ _ ((valueAbs tr _ _ _).mp v)))
      ((meetsAbs tr w p r t' hit).mpr meet)
  · intro h t _ gt sub meet
    apply (meetsAbs tr w p k t (R := fun x y => E y x)
      (R' := fun x y => RelN E A y x) (fun _ _ => Iff.rfl)).mpr
    refine h t.val t.property ((Absolute.graphIff (down tr) t w).mp gt) ?_
      ((meetsAbs tr w p r t hit).mp meet)
    intro i x v
    obtain ⟨hi,hx⟩ := inside tr t.property v
    exact (subAbs tr ⟨x,hx⟩ k).mp (sub ⟨i,hi⟩ _ ((valueAbs tr _ _ _).mpr v))
end CodingTransfer

namespace Uniform
variable {α : Type}

theorem atomMem (p k g f a h b : α) : Express.{u} (fun _ r s =>
    Atom r (s p) (s k) (s g) r (s f) (s a) (s h) (s b)) := by
  unfold Atom Binary
  repeat' first | apply pair | apply val | apply mem | apply conj | apply equiv
                | apply imp | apply ex | apply all

theorem atomEq (p k g f a h b : α) : Express.{u} (fun _ r s =>
    Atom r (s p) (s k) (s g) Eq (s f) (s a) (s h) (s b)) := by
  unfold Atom Binary
  repeat' first | apply pair | apply val | apply mem | apply eqn | apply conj | apply equiv
                | apply imp | apply ex | apply all

theorem missing (p k a g d : α) : Express.{u} (fun _ r s =>
    Missing r (fun _ => True) (s p) (s k) (s a) (s g) (s d)) := by
  unfold Missing Present setIncl
  simp only [true_and,true_implies]
  repeat' first | apply atomMem | apply atomEq | apply fn | apply val | apply mem | apply conj
                | apply equiv | apply neg | apply imp | apply ex | apply all
end Uniform

section MissingTransfer
variable {A : M}
private theorem presentAbs (tr : Core.transSet E A) (p k r g X : {x // E x A}) :
    Present (RelN E A) (fun _ => True) p k r g X ↔
    Present E (fun x => E x A) p.val k.val r.val g.val X.val := by
  have mem := atomAbs tr (R := E) (T := RelN E A) (fun _ _ => Iff.rfl) p k g
  have eq := atomAbs tr (R := Eq) (T := Eq) (fun _ _ => Subtype.ext_iff) p k g
  have seeds (h b I : {x // E x A}) :
      (∃ c, RelN E A c X ∧ Atom (RelN E A) p k g Eq h b I c) ↔
      ∃ c, E c X.val ∧ Atom E p.val k.val g.val Eq h.val b.val I.val c := by
    constructor
    · rintro ⟨c,hc,v⟩
      exact ⟨_,hc,(eq _ _ _ _).mp v⟩
    · rintro ⟨c,hc,v⟩
      exact ⟨⟨c,tr _ X.property _ hc⟩,hc,(eq _ _ _ _).mpr v⟩
  constructor
  · rintro ⟨I,f,a,_,gI,idI,_,gf,ha,t⟩
    refine ⟨I.val,f.val,a.val,I.property,(Absolute.graphIff (down tr) I k).mp gI,?_,
      f.property,(Absolute.graphIff (down tr) f k).mp gf,ha,?_⟩
    · intro i hi
      exact (valueAbs tr _ _ _).mp (idI ⟨i,tr _ k.property _ hi⟩ hi)
    · intro h b hh gh hb
      let h' : {x // E x A} := ⟨h,hh⟩
      let b' : {x // E x A} := ⟨b,tr _ r.property _ hb⟩
      exact (mem h' b' f a).symm.trans ((t h' b' trivial
        ((Absolute.graphIff (down tr) h' k).mpr gh) hb).trans (seeds h' b' I))
  · rintro ⟨I,f,a,hI,gI,idI,hf,gf,ha,t⟩
    let I' : {x // E x A} := ⟨I,hI⟩
    let f' : {x // E x A} := ⟨f,hf⟩
    let a' : {x // E x A} := ⟨a,tr _ r.property _ ha⟩
    refine ⟨I',f',a',trivial,(Absolute.graphIff (down tr) I' k).mpr gI,
      fun i hi => (valueAbs tr _ _ _).mpr (idI _ hi),
      trivial,(Absolute.graphIff (down tr) f' k).mpr gf,ha,?_⟩
    intro h b _ gh hb
    exact (mem h b f' a').trans ((t h.val b.val h.property
      ((Absolute.graphIff (down tr) h k).mp gh) hb).trans (seeds h b I').symm)

private theorem missingAbs (tr : Core.transSet E A) (p k r g d : {x // E x A}) :
    Missing (RelN E A) (fun _ => True) p k r g d ↔
    Missing E (fun x => E x A) p.val k.val r.val g.val d.val := by
  constructor
  · rintro ⟨x,_,sub,no⟩
    exact ⟨x.val,x.property,(subAbs tr x d).mp sub,no ∘ (presentAbs tr p k r g x).mpr⟩
  · rintro ⟨x,hx,sub,no⟩
    exact ⟨⟨x,hx⟩,trivial,(subAbs tr _ _).mpr sub,no ∘ (presentAbs tr _ _ _ _ _).mp⟩
end MissingTransfer

section FiniteGraphs
variable {A N k f n : M}

/-- Separation in a transitive fragment computes the external restriction. -/
theorem restrictionIn
    (frag : Fragment E (fun x => E x N) N k) (hf : E f N) (hn : E n N) :
    ∃ g, E g N ∧ isRestriction E f n g := by
  obtain ⟨tr,_,_,hk,_,sep⟩ := frag
  let X := {x // E x N}
  let _ : Nonempty X := ⟨⟨k,hk⟩⟩
  let a : X := ⟨n,hn⟩
  let b : X := ⟨f,hf⟩
  let pred := fun z : X => ∃ x, RelN E N x a ∧ ∃ y, kuratowski (RelN E N) x y z
  have defn : D (RelN E N) (fun s : Unit → X => pred (s ())) := by
    unfold pred
    repeat' first | apply pairD | apply memC | apply D.and | apply D.ex
  obtain ⟨m,p,v,hp⟩ := one (P := pred) defn
  obtain ⟨d,hd⟩ := (separationSemantics (RelN E N) p).mp (sep m p) b v
  have eq (z : X) : E z.val d.val ↔ E z.val f ∧ pred z :=
    (hd z).trans (and_congr_right fun _ => hp z)
  refine ⟨d.val,d.property,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨h,x,hx,y,hy⟩ := (eq ⟨z,tr _ d.property _ hz⟩).mp hz
    exact ⟨h,x.val,hx,y.val,(pairAbs tr _ _ _).mp hy⟩
  · rintro ⟨hz,x,hx,y,hy⟩
    have zn := tr _ hf _ hz
    obtain ⟨xa,ya⟩ := coords tr zn hy
    exact (eq ⟨z,zn⟩).mpr ⟨hz,⟨x,xa⟩,hx,⟨y,ya⟩,(pairAbs tr _ _ _).mpr hy⟩

theorem shortGraph [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (frag : Fragment E (fun x => E x N) N k) (cl : Closed E o N) (on' : E o N)
    (hn : setIncl E n o) (mem : E n N) (hf : Into E f n N) : E f N := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  let R := fun i y => E y N ∧ (E i n → graphValue E f i y)
  have d : Def₂ E R := by
    intro α i y
    exact (memC E y N).and ((memC E i n).imp (graphC E f i y))
  obtain ⟨g,hg,values⟩ := D01_09b1.Internal.selectGraph Z o R d (by
    intro i _
    by_cases h : E i n
    · obtain ⟨y,v⟩ := (hf.1.1.1 i).mp h
      exact ⟨y,hf.2 i y v,fun _ => v⟩
    · exact ⟨o,on',fun h' => (h h').elim⟩)
  have gn : E g N := cl g ⟨hg,by
    intro i y v
    obtain ⟨u,w,h,_⟩ := values i ((hg.1.1 i).mpr ⟨_,v⟩)
    rwa [unique hg v w]⟩
  obtain ⟨t,ht,rest⟩ := restrictionIn frag gn mem
  have same : f = t := by
    apply (extensionalitySemantics E).mp (zf _ ((memZF _).mpr (.inl rfl)))
    intro z
    rw [rest]
    constructor
    · intro hz
      obtain ⟨i,hi,y,pair⟩ := hf.1.2 z hz
      obtain ⟨u,⟨w,hw,q⟩,_,v⟩ := values i (hn i hi)
      have e : y = u := unique hf.1 ⟨z,hz,pair⟩ (v hi)
      subst u
      exact ⟨(pairExists E zf i y).unique q pair ▸ hw,i,hi,y,pair⟩
    · rintro ⟨hz,i,hi,y,pair⟩
      obtain ⟨u,v,_,w⟩ := values i (hn i hi)
      have e : y = u := unique hg ⟨z,hz,pair⟩ v
      subst u
      obtain ⟨t',ht',q⟩ := w hi
      exact (pairExists E zf i y).unique q pair ▸ ht'
  rwa [same]

private def ExtendsFinite (E : M → M → Prop) (o a : M) :=
  ∀ n d f y, E n o → E d o → Next E n d → Into E f n a → E y a →
    ∃ g, Into E g d a ∧ graphValue E g n y ∧
      ∀ i z, graphValue E f i z → graphValue E g i z

private theorem extendsFormula :
    Uniform.Express.{u} (fun _ r (v : Fin 2 → _) => ExtendsFinite r (v 0) (v 1)) := by
  unfold ExtendsFinite Next
  repeat' first | apply Uniform.mem | apply Uniform.eqn | apply Uniform.val | apply Uniform.into
                | apply Uniform.conj | apply Uniform.disj | apply Uniform.equiv
                | apply Uniform.imp | apply Uniform.all | apply Uniform.ex

private theorem extendsOfClosed [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (frag : Fragment E (fun x => E x N) N k)
    (cl : Closed E o N) (on' : E o N) {a : M} (ha : E a N) :
    ExtendsFinite (RelN E N) ⟨o,on'⟩ ⟨a,ha⟩ := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  have tr := frag.1
  intro i j t y hi hj step it hy
  have s := Absolute.nextUp (down tr) (i := i) (j := j) step
  obtain ⟨g,⟨app,seq⟩,_⟩ := ((finiteSequences E zf o ho a).2 i.val hi).2 t.val
    ((Absolute.finiteIff (down tr) ⟨a,ha⟩ i t).mp it) |>.2.2 y.val hy j.val s
  have mem := shortGraph Z frag cl on' ((omegaOrder E zf o ho).1 _ hj) j.property
    (f := g) ⟨seq.1,fun u v h => tr a ha v (seq.2 u v h)⟩
  let g' : {x // E x N} := ⟨g,mem⟩
  refine ⟨g',(Absolute.finiteIff (down tr) ⟨a,ha⟩ j g').mpr seq,?_,?_⟩
  · obtain ⟨z,hz⟩ := (pairExists E zf i.val y.val).exists
    exact (valueAbs tr _ _ _).mpr ⟨z,(app z).mpr (.inr hz),hz⟩
  · intro u v h
    obtain ⟨z,hz,pair⟩ := (valueAbs tr _ _ _).mp h
    exact (valueAbs tr _ _ _).mpr ⟨z,(app z).mpr (.inl hz),pair⟩

open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/-- The induction quantifies over graphs in V, including graphs whose
length is a nonstandard natural of the interpreting structure. -/
private theorem finiteOfExtends [Nonempty M] (Z : modelsZF E)
    (ho : Omega.leastInductive E o) (tr : Core.transSet E A)
    {a : M} (oa : E o A) (ha : E a A)
    (ext : ExtendsFinite (RelN E A) ⟨o,oa⟩ ⟨a,ha⟩) :
    ∀ d, E d o → ∀ g, Into E g d a → E g A := by
  let bad := fun d => ∃ g, Into E g d a ∧ ¬ E g A
  have form : D E (fun s : Unit → M => bad (s ())) := by
    unfold bad Into
    have gr {α : Type} (x y : α) : D E (fun s => graphOn E (s x) (s y)) :=
      ⟨Bool,inferInstance,Core.functionGraph true false,
        fun b => if b then .inl x else .inl y,fun _ => (graphFormulas E _ true false true).2.2.1⟩
    repeat' first | apply gr | apply graphD | apply memC | apply D.neg | apply D.and
                  | apply D.imp | apply D.ex | apply D.all
  intro d hd g hg
  by_contra fail
  obtain ⟨j,hj,⟨h,seq,no⟩,least⟩ := minimal Z o bad form ⟨d,hd,g,hg,fail⟩
  rcases ((omegaOrder E Z o ho).2 j hj).2.2.1 with zero|⟨i,hi,s⟩
  · have e : h = j := by
      apply (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl)))
      intro z
      exact iff_of_false (fun hz => by
        obtain ⟨x,hx,_⟩ := seq.1.2 z hz
        exact zero x hx) (zero z)
    exact no (e.symm ▸ tr _ oa _ hj)
  obtain ⟨r,y,hr,hy,app⟩ := Absolute.splitLast Z ho hi s (a := a) (f := h) seq
  have ij := (s i).mpr (.inr rfl)
  have ra : E r A := Classical.byContradiction (fun n => least i ij hi ⟨r,hr,n⟩)
  let i' : {x // E x A} := ⟨i,tr _ oa _ hi⟩
  let j' : {x // E x A} := ⟨j,tr _ oa _ hj⟩
  let r' : {x // E x A} := ⟨r,ra⟩
  let y' : {x // E x A} := ⟨y,tr _ ha _ hy⟩
  obtain ⟨u,gu,v,lift⟩ := ext i' j' r' y' hi hj (nextDown s)
    ((Absolute.finiteIff (down tr) ⟨a,ha⟩ i' r').mpr hr) hy
  have graph := (Absolute.graphIff (down tr) u j').mp gu.1
  have sub (x z) (vz : graphValue E h x z) : graphValue E u.val x z := by
    obtain ⟨b,hb,q⟩ := vz
    rcases (app b).mp hb with hb|hp
    · have hv : graphValue E r x z := ⟨b,hb,q⟩
      obtain ⟨hx,hz⟩ := inside tr ra hv
      exact (valueAbs tr _ _ _).mp
        (lift ⟨x,hx⟩ ⟨z,hz⟩ ((valueAbs tr _ _ _).mpr hv))
    · obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique q hp
      exact (valueAbs tr _ _ _).mp v
  have e : h = u.val := by
    apply graphExt Z seq.1 graph
    intro x z
    refine ⟨sub x z,fun vz => ?_⟩
    obtain ⟨w,hw⟩ := (seq.1.1.1 x).mp ((graph.1.1 x).mpr ⟨z,vz⟩)
    exact unique graph (sub x w hw) vz ▸ hw
  exact no (e.symm ▸ u.property)

theorem finiteGraphs [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o)
    (frag : Fragment E (fun x => E x N) N k)
    {s : M} (t : Target E I A N s) (tr : Core.transSet E A)
    (el : Instances E A N s) (oa : E o A) :
    ∀ a, E a A → ∀ d, E d o → ∀ g, Into E g d a → E g A := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  have em := t.2.2.1
  have fix := fixesOmega zf ho tr t.1 oa em el
  intro a ha
  obtain ⟨b,hb⟩ := (em.1.1.1.1 a).mp ha
  let w : {x // E x A} := ⟨o,oa⟩
  let x : {x // E x A} := ⟨a,ha⟩
  let v : {x // E x N} := ⟨o,em.1.2 _ _ fix⟩
  let y : {x // E x N} := ⟨b,em.1.2 _ _ hb⟩
  let _ : Nonempty {x // E x A} := ⟨w⟩
  let _ : Nonempty {x // E x N} := ⟨v⟩
  obtain ⟨p,hp⟩ := extendsFormula.{u}
  have e := el 2 p ![w,x] ![v,y] (by intro i; fin_cases i; exact fix; exact hb)
  apply finiteOfExtends zf ho tr oa ha
  exact (hp _ (RelN E A) ![w,x]).mp (e.mpr ((hp _ (RelN E N) ![v,y]).mpr
    (extendsOfClosed Z ho frag t.2.1 v.property y.property)))

end FiniteGraphs

namespace Uniform
variable {α : Type}

theorem tuple (p a n f y : α) : Express.{u} (fun _ r s =>
    Tuple r (s p) (s a) (s n) (s f) (s y)) := by
  unfold Tuple Next
  repeat' first | apply fold | apply into | apply val | apply mem | apply eqn | apply disj
                | apply equiv | apply conj | apply ex | apply all

theorem substTest (p a n m f x y : α) : Express.{u} (fun _ r s =>
    Substitution r (fun _ => True) (s p) (s a) (s n) (s m) (s f) (s x) (s y)) := by
  unfold Substitution
  simp only [true_and,true_implies]
  repeat' first | apply tuple | apply val | apply mem | apply equiv | apply conj
                | apply imp | apply ex | apply all

theorem projTest (p a n i x y : α) : Express.{u} (fun _ r s =>
    Projection r (fun _ => True) (s p) (s a) (s n) (s i) (s x) (s y)) := by
  unfold Projection
  simp only [true_implies]
  repeat' first | apply tuple | apply pair | apply val | apply mem | apply equiv | apply conj
                | apply imp | apply ex | apply all
end Uniform

section TupleTransfer
variable {A : M}

private def FiniteClosed (E : M → M → Prop) (o A : M) :=
  ∀ a, E a A → ∀ d, E d o → ∀ g, Into E g d a → E g A

private theorem tupleInside {a n p f y : M} (tr : Core.transSet E A) (ha : E a A)
    (h : Tuple E p a n f y) : E y A := by
  obtain ⟨_,c,i,_,h,v⟩ := h
  exact tr _ ha _ (h.1.2 i y v)

private theorem tupleAbs (tr : Core.transSet E A) (cl : FiniteClosed E o A)
    (p a n f y : {x // E x A}) (hn : E n.val o) :
    Tuple (RelN E A) p a n f y ↔ Tuple E p.val a.val n.val f.val y.val := by
  refine and_congr (Absolute.finiteIff (down tr) a n f) ?_
  constructor
  · rintro ⟨c,i,s,h,v⟩
    exact ⟨c.val,i.val,Absolute.nextUp (down tr) (i := i) (j := n) s,
      (foldAbs tr _ _ _ _ _).mp h,(valueAbs tr _ _ _).mp v⟩
  · rintro ⟨c,i,s,h,v⟩
    exact ⟨⟨c,cl a.val a.property n.val hn c h.1⟩,⟨i,tr _ n.property _ ((s i).mpr (.inr rfl))⟩,
      nextDown s,(foldAbs tr _ _ _ _ _).mpr h,(valueAbs tr _ _ _).mpr v⟩

private theorem substAbs (tr : Core.transSet E A) (cl : FiniteClosed E o A)
    (p a n m f X Y : {x // E x A}) (hn : E n.val o) (hm : E m.val o) :
    Substitution (RelN E A) (fun _ => True) p a n m f X Y ↔
    Substitution E (fun x => E x A) p.val a.val n.val m.val f.val X.val Y.val := by
  have rhs (t : {x // E x A}) :
      (∃ s x, True ∧ Tuple (RelN E A) p a n s x ∧ RelN E A x X ∧
        ∀ i j z, graphValue (RelN E A) f i j → graphValue (RelN E A) t j z →
          graphValue (RelN E A) s i z) ↔
      ∃ s x, E s A ∧ Tuple E p.val a.val n.val s x ∧ E x X.val ∧
        ∀ i j z, graphValue E f.val i j → graphValue E t.val j z → graphValue E s i z := by
    constructor
    · rintro ⟨s,x,_,seq,hx,r⟩
      refine ⟨s.val,x.val,s.property,(tupleAbs tr cl _ _ _ _ _ hn).mp seq,hx,?_⟩
      intro i j z v w
      obtain ⟨hi,hj⟩ := inside tr f.property v
      exact (valueAbs tr _ _ _).mp (r ⟨i,hi⟩ ⟨j,hj⟩ ⟨z,(inside tr t.property w).2⟩
        ((valueAbs tr _ _ _).mpr v) ((valueAbs tr _ _ _).mpr w))
    · rintro ⟨s,x,hs,seq,hx,r⟩
      exact ⟨⟨s,hs⟩,⟨x,tr _ X.property _ hx⟩,trivial,
        (tupleAbs tr cl _ _ _ _ _ hn).mpr seq,hx,fun i j z v w =>
          (valueAbs tr _ _ _).mpr (r _ _ _ ((valueAbs tr _ _ _).mp v) ((valueAbs tr _ _ _).mp w))⟩
  constructor
  · intro h t y ht seq
    exact (h ⟨t,ht⟩ ⟨y,tupleInside tr a.property seq⟩ trivial
      ((tupleAbs tr cl _ _ _ _ _ hm).mpr seq)).trans (rhs ⟨t,ht⟩)
  · intro h t y _ seq
    exact (h t.val y.val t.property ((tupleAbs tr cl _ _ _ _ _ hm).mp seq)).trans (rhs t).symm

private theorem projAbs (tr : Core.transSet E A) (cl : FiniteClosed E o A)
    (p a n i X Y : {x // E x A}) (hn : E n.val o) :
    Projection (RelN E A) (fun _ => True) p a n i X Y ↔
    Projection E (fun x => E x A) p.val a.val n.val i.val X.val Y.val := by
  have rhs (t y : {x // E x A}) :
      (∃ b z w, graphValue (RelN E A) t i b ∧ RelN E A z b ∧
        Pair (RelN E A) p y z w ∧ RelN E A w X) ↔
      ∃ b z w, graphValue E t.val i.val b ∧ E z b ∧ Pair E p.val y.val z w ∧ E w X.val := by
    constructor
    · rintro ⟨b,z,w,v,m,h,u⟩
      exact ⟨_,_,_,(valueAbs tr _ _ _).mp v,m,(codeAbs tr _ _ _ _).mp h,u⟩
    · rintro ⟨b,z,w,v,m,h,u⟩
      have hb := (inside tr t.property v).2
      exact ⟨⟨b,hb⟩,⟨z,tr _ hb _ m⟩,⟨w,tr _ X.property _ u⟩,
        (valueAbs tr _ _ _).mpr v,m,(codeAbs tr _ _ _ _).mpr h,u⟩
  constructor
  · intro h t y ht seq
    let y' : {x // E x A} := ⟨y,tupleInside tr a.property seq⟩
    exact (h ⟨t,ht⟩ y' trivial ((tupleAbs tr cl _ _ _ _ _ hn).mpr seq)).trans (rhs ⟨t,ht⟩ y')
  · intro h t y _ seq
    exact (h t.val y.val t.property ((tupleAbs tr cl _ _ _ _ _ hn).mp seq)).trans (rhs t y).symm
end TupleTransfer

/-- In the supplier we can test the domain pointwise. The definition in
V asks for a set coding the domain, but does not put that set in the supplier. -/
private def DomainLaw (E : M → M → Prop) (g k : M) :=
  (∀ x, setIncl E x k ↔ ∃ y, graphValue E g x y) ∧
  (∀ x, setIncl E x k → ∃! y, graphValue E g x y) ∧
  ∀ z, E z g → ∃ x y, kuratowski E x y z

private def InternalLaws (E : M → M → Prop) (o p k r g : M) :=
  DomainLaw E g k ∧
  (∀ X Y, graphValue E g X Y → setIncl E Y r ∧ ∀ i, E i k → (E i X ↔ E i Y)) ∧
  graphValue E g k r ∧ (∀ i, E i k → graphValue E g i i) ∧
  (∃ X Y, graphValue E g X Y ∧ Binary E p k X Eq ∧ Binary E p r Y Eq) ∧
  (∃ X Y, graphValue E g X Y ∧ Binary E p k X E ∧ Binary E p r Y E) ∧
  ∀ X Y, graphValue E g X Y →
    (∃ A B, graphValue E g A B ∧ (∀ z, E z A ↔ E z k ∧ ¬ E z X) ∧
      (∀ z, E z B ↔ E z r ∧ ¬ E z Y)) ∧
    (∀ U V, graphValue E g U V → ∃ A B, graphValue E g A B ∧
      (∀ z, E z A ↔ E z X ∧ E z U) ∧ (∀ z, E z B ↔ E z Y ∧ E z V)) ∧
    ∀ n, E n o → ¬ InternalIteration.Zero E n →
      (∀ m f, E m o → Into E f n m →
        ∃ A B, graphValue E g A B ∧ Substitution E (fun _ => True) p k n m f X A ∧
          Substitution E (fun _ => True) p r n m f Y B) ∧
      ∀ i, E i n → ∃ A B, graphValue E g A B ∧ Projection E (fun _ => True) p k n i X A ∧
        Projection E (fun _ => True) p r n i Y B

namespace Uniform
variable {α : Type}

private theorem kur (x y z : α) :
    Express.{u} (fun _ r s => kuratowski r (s x) (s y) (s z)) :=
  ⟨Core.pair x y z,fun _ _ r s => (graphFormulas r s x y z).1⟩

private theorem domLaw (g k : α) :
    Express.{u} (fun _ r s => DomainLaw r (s g) (s k)) := by
  unfold DomainLaw setIncl ExistsUnique
  repeat' first | apply kur | apply val | apply mem | apply eqn | apply conj
                | apply equiv | apply imp | apply ex | apply all

set_option maxHeartbeats 800000 in
private theorem laws (o p k a g : α) :
    Express.{u} (fun _ r s => InternalLaws r (s o) (s p) (s k) (s a) (s g)) := by
  unfold InternalLaws Binary setIncl InternalIteration.Zero
  repeat' first | apply domLaw | apply substTest | apply projTest | apply pair
                | apply into | apply val | apply mem | apply eqn | apply conj
                | apply equiv | apply neg | apply imp | apply ex | apply all
end Uniform

section Laws
variable {A : M}

private theorem domLawAbs [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (g k : {x // E x A}) :
    DomainLaw (RelN E A) g k ↔ ∃ d, (∀ X, E X d ↔ E X A ∧ setIncl E X k.val) ∧
      graphOn E g.val d := by
  constructor
  · rintro ⟨dom,un,junk⟩
    obtain ⟨d,hd⟩ := (existsDomain E Z g.val).exists
    have spec (x) : E x d ↔ E x A ∧ setIncl E x k.val := by
      rw [hd]
      constructor
      · rintro ⟨y,hy⟩
        obtain ⟨hx,ha⟩ := inside tr g.property hy
        exact ⟨hx,(subAbs tr ⟨x,hx⟩ k).mp ((dom _).mpr ⟨⟨y,ha⟩,(valueAbs tr _ _ _).mpr hy⟩)⟩
      · rintro ⟨hx,sub⟩
        obtain ⟨y,hy⟩ := (dom ⟨x,hx⟩).mp ((subAbs tr _ _).mpr sub)
        exact ⟨_,(valueAbs tr _ _ _).mp hy⟩
    refine ⟨d,spec,⟨hd,?_⟩,?_⟩
    · intro x hx
      obtain ⟨ha,sub⟩ := (spec x).mp hx
      obtain ⟨y,hy,u⟩ := un ⟨x,ha⟩ ((subAbs tr _ _).mpr sub)
      exact ⟨y.val,(valueAbs tr _ _ _).mp hy,fun z hz => congrArg Subtype.val
        (u ⟨z,(inside tr g.property hz).2⟩ ((valueAbs tr _ _ _).mpr hz))⟩
    · intro z hz
      obtain ⟨x,y,p⟩ := junk ⟨z,tr _ g.property _ hz⟩ hz
      have q := (pairAbs tr _ _ _).mp p
      exact ⟨_,(hd _).mpr ⟨_,z,hz,q⟩,_,q⟩
  · rintro ⟨d,hd,tab⟩
    refine ⟨fun x => ⟨?_,?_⟩,?_,?_⟩
    · intro sub
      obtain ⟨y,hy⟩ := (tab.1.1 x.val).mp ((hd _).mpr ⟨x.property,(subAbs tr _ _).mp sub⟩)
      exact ⟨⟨y,(inside tr g.property hy).2⟩,(valueAbs tr _ _ _).mpr hy⟩
    · rintro ⟨y,hy⟩
      exact (subAbs tr x k).mpr ((hd _).mp
        ((tab.1.1 _).mpr ⟨_,(valueAbs tr _ _ _).mp hy⟩)).2
    · intro x sub
      obtain ⟨y,hy,u⟩ := tab.1.2 x.val ((hd _).mpr ⟨x.property,(subAbs tr _ _).mp sub⟩)
      exact ⟨⟨y,(inside tr g.property hy).2⟩,(valueAbs tr _ _ _).mpr hy,
        fun z hz => Subtype.ext (u _ ((valueAbs tr _ _ _).mp hz))⟩
    · intro z hz
      obtain ⟨x,_,y,p⟩ := tab.2 z.val hz
      obtain ⟨hx,hy⟩ := coords tr z.property p
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,(pairAbs tr _ _ _).mpr p⟩

private theorem binaryAbs (tr : Core.transSet E A) (p k X : {x // E x A})
    {R : M → M → Prop} {T : {x // E x A} → {x // E x A} → Prop}
    (e : ∀ x y, T x y ↔ R x.val y.val) :
    Binary (RelN E A) p k X T ↔ Binary E p.val k.val X.val R := by
  constructor
  · intro h x y z hx hy hz
    exact (h ⟨x,tr _ k.property _ hx⟩ ⟨y,tr _ k.property _ hy⟩
      ⟨z,codeInside tr p.property hz⟩ hx hy ((codeAbs tr _ _ _ _).mpr hz)).trans (e _ _)
  · intro h x y z hx hy hz
    exact (h _ _ _ hx hy ((codeAbs tr _ _ _ _).mp hz)).trans (e x y).symm

private theorem exEntry (tr : Core.transSet E A) (g : {x // E x A})
    {P : {x // E x A} → {x // E x A} → Prop} {Q : M → M → Prop}
    (e : ∀ x y, P x y ↔ Q x.val y.val) :
    (∃ x y, graphValue (RelN E A) g x y ∧ P x y) ↔
      ∃ x y, graphValue E g.val x y ∧ Q x y := by
  constructor
  · rintro ⟨x,y,v,h⟩
    exact ⟨_,_,(valueAbs tr _ _ _).mp v,(e x y).mp h⟩
  · rintro ⟨x,y,v,h⟩
    obtain ⟨hx,hy⟩ := inside tr g.property v
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,(valueAbs tr _ _ _).mpr v,(e _ _).mpr h⟩

private theorem allEntry (tr : Core.transSet E A) (g : {x // E x A})
    {P : {x // E x A} → {x // E x A} → Prop} {Q : M → M → Prop}
    (e : ∀ x y, P x y ↔ Q x.val y.val) :
    (∀ x y, graphValue (RelN E A) g x y → P x y) ↔
      ∀ x y, graphValue E g.val x y → Q x y := by
  constructor
  · intro h x y v
    obtain ⟨hx,hy⟩ := inside tr g.property v
    exact (e ⟨x,hx⟩ ⟨y,hy⟩).mp (h _ _ ((valueAbs tr _ _ _).mpr v))
  · exact fun h x y v => (e x y).mpr (h _ _ ((valueAbs tr _ _ _).mp v))

private theorem allMem (tr : Core.transSet E A) (a : {x // E x A})
    {P : {x // E x A} → Prop} {Q : M → Prop}
    (e : ∀ x, E x.val a.val → (P x ↔ Q x.val)) :
    (∀ x, RelN E A x a → P x) ↔ ∀ x, E x a.val → Q x :=
  ⟨fun h x hx => (e ⟨x,tr _ a.property _ hx⟩ hx).mp (h _ hx),
    fun h x hx => (e x hx).mpr (h _ hx)⟩

private theorem regionAbs (tr : Core.transSet E A) (b k : {x // E x A})
    {P : {x // E x A} → Prop} {Q : M → Prop} (e : ∀ x, P x ↔ Q x.val) :
    (∀ z, RelN E A z b ↔ RelN E A z k ∧ P z) ↔
      ∀ z, E z b.val ↔ E z k.val ∧ Q z := by
  constructor
  · intro h z
    constructor
    · intro hz
      let x : {x // E x A} := ⟨z,tr _ b.property _ hz⟩
      exact ((h x).mp hz).imp_right (e x).mp
    · rintro ⟨hz,q⟩
      let x : {x // E x A} := ⟨z,tr _ k.property _ hz⟩
      exact (h x).mpr ⟨hz,(e x).mpr q⟩
  · intro h z
    exact (h z.val).trans (and_congr Iff.rfl (e z).symm)

set_option maxHeartbeats 600000 in
private theorem lawsAbs [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (cl : FiniteClosed E o A) (oa : E o A) (p k r g : {x // E x A}) :
    InternalLaws (RelN E A) ⟨o,oa⟩ p k r g ↔
      Preserves E (fun x => E x A) o p.val k.val r.val g.val := by
  let w : {x // E x A} := ⟨o,oa⟩
  refine and_congr (domLawAbs Z tr g k) (and_congr ?_ (and_congr
    (valueAbs tr _ _ _) (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))))
  · apply allEntry tr g
    intro x y
    exact (and_congr (subAbs tr y r) (allMem tr k (Q := fun i => E i x.val ↔ E i y.val) (fun _ _ => Iff.rfl))).trans
      (iff_and_self.mpr (fun _ => y.property))
  · exact allMem tr k fun i _ => valueAbs tr g i i
  · apply exEntry tr g
    intro x y
    exact and_congr (binaryAbs tr p k x fun _ _ => Subtype.ext_iff)
      (binaryAbs tr p r y fun _ _ => Subtype.ext_iff)
  · apply exEntry tr g
    intro x y
    exact and_congr (binaryAbs tr p k x fun _ _ => Iff.rfl)
      (binaryAbs tr p r y fun _ _ => Iff.rfl)
  · apply allEntry tr g
    intro x y
    refine and_congr (exEntry tr g ?_) (and_congr (allEntry tr g ?_) (allMem tr w ?_))
    · intro a b
      exact and_congr (regionAbs tr a k fun _ => Iff.rfl) (regionAbs tr b r fun _ => Iff.rfl)
    · intro u v
      apply exEntry tr g
      intro a b
      exact and_congr (regionAbs tr a x fun _ => Iff.rfl) (regionAbs tr b y fun _ => Iff.rfl)
    · intro n hn
      refine imp_congr (not_congr (zeroAbs tr n)) (and_congr ?_ (allMem tr n ?_))
      · have sub (m f : {x // E x A}) (hm : E m.val o) :=
          exEntry tr g (P := fun a b =>
            Substitution (RelN E A) (fun _ => True) p k n m f x a ∧
            Substitution (RelN E A) (fun _ => True) p r n m f y b)
            (Q := fun a b =>
            Substitution E (fun z => E z A) p.val k.val n.val m.val f.val x.val a ∧
            Substitution E (fun z => E z A) p.val r.val n.val m.val f.val y.val b)
            (fun a b => and_congr (substAbs tr cl p k n m f x a hn hm)
              (substAbs tr cl p r n m f y b hn hm))
        constructor
        · intro h m f hm hf seq
          let m' : {x // E x A} := ⟨m,tr _ oa _ hm⟩
          let f' : {x // E x A} := ⟨f,hf⟩
          exact (sub m' f' hm).mp (h m' f' hm ((Absolute.finiteIff (down tr) m' n f').mpr seq))
        · intro h m f hm seq
          exact (sub m f hm).mpr (h m.val f.val hm f.property
            ((Absolute.finiteIff (down tr) m n f).mp seq))
      · intro i _
        apply exEntry tr g
        intro a b
        exact and_congr (projAbs tr cl p k n i x a hn) (projAbs tr cl p r n i y b hn)
end Laws

/-- All extender clauses except those involving the other model, in
the language of the supplier. -/
private def LocalExtender (E : M → M → Prop) (w p k a g : M) :=
  Coding E p k ∧ Coding E p a ∧ InternalLaws E w p k a g ∧
  Complete E (fun _ => True) w p k a g ∧ Missing E (fun _ => True) p k a g a ∧
  ∀ d, E d a → ¬ Missing E (fun _ => True) p k a g d

private theorem localFormula : Uniform.Express.{u} (fun _ r (s : Fin 5 → _) =>
    LocalExtender r (s 0) (s 1) (s 2) (s 3) (s 4)) := by
  unfold LocalExtender
  repeat' first | apply Uniform.coding | apply Uniform.laws | apply Uniform.complete
                | apply Uniform.missing | apply Uniform.conj | apply Uniform.mem
                | apply Uniform.neg | apply Uniform.imp | apply Uniform.all

private theorem localAbs [Nonempty M] (Z : modelsZF E) {A : M} (tr : Core.transSet E A)
    (cl : FiniteClosed E o A) (oa : E o A) (p k r g : {x // E x A}) :
    LocalExtender (RelN E A) ⟨o,oa⟩ p k r g ↔
    Coding E p.val k.val ∧ Coding E p.val r.val ∧
    Preserves E (fun x => E x A) o p.val k.val r.val g.val ∧
    Complete E (fun x => E x A) o p.val k.val r.val g.val ∧
    Missing E (fun x => E x A) p.val k.val r.val g.val r.val ∧
    ∀ d, E d r.val → ¬ Missing E (fun x => E x A) p.val k.val r.val g.val d :=
  and_congr (codingAbs Z tr p k) (and_congr (codingAbs Z tr p r)
    (and_congr (lawsAbs Z tr cl oa p k r g)
      (and_congr (completeAbs tr _ _ _ _ _) (and_congr (missingAbs tr _ _ _ _ _)
        (allMem tr r (fun d _ => not_congr (missingAbs tr p k r g d)))))))

/-- Transfer the extender to the two targets. The completeness assertion
in Legal remains relative to the supplier, and ambientComplete upgrades
it for tests from the entire interpreting model. -/
theorem moveLegal [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o)
    {A B k r g N P s π l φ F : M}
    (tr : Core.transSet E A) (el : Instances E A N s)
    (legal : Legal E (fun x => E x A) (fun x => E x B) o k r g)
    (c : Compared E I A B k r g N P s π l φ F) :
    Legal E (fun x => E x N) (fun x => E x P) o l φ F := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  obtain ⟨ka,ra,ga,_,_,_,inac,p,pa,hp⟩ := legal
  have em := c.supplier.2.2.1
  have tn := c.supplier.1
  have oa := tr _ ra _ inac.2.1
  have fix := fixesOmega zf ho tr tn oa em el
  obtain ⟨q,hq⟩ := (em.1.1.1.1 p).mp pa
  have on' := em.1.2 _ _ fix
  have qn := em.1.2 _ _ hq
  have ln := em.1.2 _ _ c.critical.1
  have φn := em.1.2 _ _ c.support
  have fn' := em.1.2 _ _ c.extender
  refine ⟨ln,φn,fn',c.parent.2.2.1.1.2 _ _ c.critical.2,c.less,c.shared,
    moveInaccessible zf ho tr tn em el c.support inac,q,qn,?_⟩
  have ca : FiniteClosed E o A := finiteGraphs Z ho c.first c.supplier tr el oa
  have cn : FiniteClosed E o N := by
    intro a ha d hd u hu
    exact shortGraph Z c.first c.supplier.2.1 on' ((omegaOrder E zf o ho).1 _ hd)
      (tn _ on' _ hd) (f := u) ⟨hu.1,fun i y h => tn _ ha y (hu.2 i y h)⟩
  let v : Fin 5 → {x // E x A} := ![⟨o,oa⟩,⟨p,pa⟩,⟨k,ka⟩,⟨r,ra⟩,⟨g,ga⟩]
  let w : Fin 5 → {x // E x N} := ![⟨o,on'⟩,⟨q,qn⟩,⟨l,ln⟩,⟨φ,φn⟩,⟨F,fn'⟩]
  let _ : Nonempty {x // E x A} := ⟨v 0⟩
  let _ : Nonempty {x // E x N} := ⟨w 0⟩
  obtain ⟨t,ht⟩ := localFormula.{u}
  have move := el 5 t v w (by
    intro i
    fin_cases i
    · exact fix
    · exact hq
    · exact c.critical.1
    · exact c.support
    · exact c.extender)
  have src := (localAbs zf tr ca oa (v 1) (v 2) (v 3) (v 4)).mpr hp
  have dst := (ht _ (RelN E N) w).mp (move.mp ((ht _ (RelN E A) v).mpr src))
  exact (localAbs zf tn cn on' (w 1) (w 2) (w 3) (w 4)).mp dst

/-- A function on k with values in its power set is small compared
with any limit level strictly above k. This includes the pair codes. -/
theorem smallGraph [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    {A d k r X f : M} (tr : Core.transSet E A) (h : Level E (fun x => E x A) r X)
    (lim : ∀ i, E i r → ∃ j, E j r ∧ E i j)
    (lt : E k r) (hf : E f A) (tab : graphOn E f d) (dk : setIncl E d k)
    (sub : ∀ i y, graphValue E f i y → setIncl E y k) : E f X := by
  obtain ⟨H,hit,top,rule⟩ := levelCover Z tr h
  obtain ⟨a,ha,ka⟩ := lim k lt
  obtain ⟨b,hb,ab⟩ := lim a ha
  obtain ⟨c,hc,bc⟩ := lim b hb
  obtain ⟨K,hK,inc⟩ := hit k lt
  obtain ⟨U,hU,_⟩ := hit a ha
  obtain ⟨V,hV,_⟩ := hit b hb
  obtain ⟨W,hW,_⟩ := hit c hc
  apply rule _ _ top f hf c W hc hW
  intro z hz
  obtain ⟨i,hi,y,pair⟩ := tab.2 z hz
  have za := tr _ hf _ hz
  obtain ⟨ia,ya⟩ := coords tr za pair
  have val : graphValue E f i y := ⟨z,hz,pair⟩
  have iu := rule _ _ hU i ia k K ka hK (fun t ht => inc _ ((ordMember h.2.2.1 lt).1 i (dk _ hi) t ht))
  have yu := rule _ _ hU y ya k K ka hK (fun t ht => inc _ (sub i y val t ht))
  obtain ⟨s,hs,p,hp,hz'⟩ := pair
  have sv := rule _ _ hV s (tr _ za _ ((hz' s).mpr (.inl rfl))) a U ab hU
    (fun t ht => ((hs t).mp ht).elim (fun e => e.symm ▸ iu) (fun e => e.symm ▸ iu))
  have pv := rule _ _ hV p (tr _ za _ ((hz' p).mpr (.inr rfl))) a U ab hU
    (fun t ht => ((hp t).mp ht).elim (fun e => e.symm ▸ iu) (fun e => e.symm ▸ yu))
  exact rule _ _ hW z za b V bc hV
    fun t ht => ((hz' t).mp ht).elim (fun e => e.symm ▸ sv) (fun e => e.symm ▸ pv)

private theorem boundedLimit [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) {A r : M} (tr : Core.transSet E A) (cl : Closed E o A)
    (hr : E r A) (lt : E o r)
    (bound : ∀ d f, E d r → E f A → Into E f d r → ∃ j, E j r ∧ Into E f d j) :
    ∀ i, E i r → ∃ j, E j r ∧ E i j := by
  intro i hi
  have defn : Def₂ E (fun _ y => y = i) := by
    intro α _ y
    exact (ExtenderTruth.Ambient.eqD E true false).sub (fun b => if b then .inl y else .inr i)
  obtain ⟨g,tab,vals⟩ := D01_09b1.Internal.selectGraph Z o (fun _ y => y = i) defn (fun _ _ => ⟨i,rfl⟩)
  have c (x y) (v : graphValue E g x y) : y = i := by
    obtain ⟨z,w,e⟩ := vals x ((tab.1.1 x).mpr ⟨_,v⟩)
    exact (unique tab v w).trans e
  have seq : Into E g o r := ⟨tab,fun x y v => (c x y v).symm ▸ hi⟩
  have ga := cl g ⟨tab,fun x y v => tr _ hr _ (seq.2 x y v)⟩
  obtain ⟨j,hj,u⟩ := bound _ _ lt ga seq
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨y,v,rfl⟩ := vals z hz
  exact ⟨j,hj,u.2 z y v⟩

theorem inaccessibleLimit [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) {A r : M} (tr : Core.transSet E A) (cl : Closed E o A)
    (hr : E r A) (inac : Inaccessible E (fun x => E x A) o r) :
    ∀ i, E i r → ∃ j, E j r ∧ E i j :=
  boundedLimit Z ho tr cl hr inac.2.1 inac.2.2.1

private theorem supportAt [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    {t D i b k r g β A C U J : M} (data : Data E I t D)
    (hi : E i o) (active : Active E t i b k r g) (row : Row E D i β A C U J) :
    Core.transSet E A ∧ E r A ∧ Inaccessible E (fun x => E x A) o r := by
  have hb : E b o := (parentLe data hi active).elim
    ((omegaOrder E Z o ho).1 i hi b) (fun h => h.symm ▸ hi)
  obtain ⟨j,hj,next⟩ := ho.1.2 i hi
  obtain ⟨_,_,_,_,γ,B,F,W,K,_,_,rb,_⟩ := data.rows b hb
  obtain ⟨_,_,_,_,d,Q,G,X,L,_,_,rj,_⟩ := data.rows j hj
  have step := data.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi next active row rb rj
  exact ⟨step.supplier.1,step.margin.2.1,step.legal.2.2.2.2.2.2.1⟩

/-- At a jump the earlier support supplies room for the small functions.
For a direct edge the two entries of the target table are identical. -/
theorem shareFunctions [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    {t D i b k r g P σ γ B Y Z' O A N P' s π l φ F : M}
    (data : Data E I t D) (hist : History E I t D i P σ)
    (hi : E i o) (act : Active E t i b k r g)
    (row : Row E D b γ B Y Z' O)
    (hn : graphValue E P i N) (hp : graphValue E P b P')
    (hs : graphValue E σ i s) (hπ : graphValue E σ b π)
    (c : Compared E I A B k r g N P' s π l φ F) :
    ∀ f, graphOn E f l → (∀ i y, graphValue E f i y → setIncl E y l) → (E f P' ↔ E f N) := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  intro f tab sub
  rcases parentLe data hi act with jump|rfl
  · have hb := (omegaOrder E zf o ho).1 i hi b jump
    obtain ⟨a,h,u,e,_,_,_,_,_,active,_⟩ := data.rows b hb
    have lt := data.jumps i b k r g a h u e hi jump act active
    obtain ⟨tr,ub,inac⟩ := supportAt zf ho data hb active row
    have em := c.parent.2.2.1
    have el := inst _ _ _ em
    obtain ⟨ψ,hψ⟩ := (em.1.1.1.1 u).mp ub
    have moved := moveInaccessible zf ho tr c.parent.1 em el hψ inac
    have lim := inaccessibleLimit Z ho c.parent.1 c.parent.2.1 (em.1.2 _ _ hψ) moved
    have lt' := (moveMembership em el c.critical.2 hψ).mp lt
    obtain ⟨_,⟨X,left,right⟩,_⟩ := hist.coherence b i a h u e γ B Y Z' O
      P' N π s ψ jump (.inr rfl) active row hp hn hπ hs hψ
    exact ⟨fun hf => c.supplier.1 X right.2.1 f
        (smallGraph Z c.parent.1 left lim lt' hf tab (fun _ => id) sub),
      fun hf => c.parent.1 X left.2.1 f
        (smallGraph Z c.supplier.1 right lim lt' hf tab (fun _ => id) sub)⟩
  · obtain ⟨_,_,table,_⟩ := hist.tables
    rw [unique table hp hn]

/-- To transfer all subsets it suffices to normalize the representatives
in the parent. Both the identity and the normalized functions transfer
by the same small-graph argument. -/
theorem transferNormalized [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    {N P S l φ F p W f : M} (frag : Fragment E (fun x => E x N) N l)
    (hp : E p N) (hg : E F N) (hr : E φ N) (ord : isOrdSet E l)
    (share : ∀ f, graphOn E f l → (∀ i y, graphValue E f i y → setIncl E y l) →
      (E f P ↔ E f N))
    (hf : E f P) (tab : graphOn E f l) (identity : ∀ i, E i l → graphValue E f i i)
    (seeds : ∀ b, E b φ → Name E W f b b)
    (atom : ∀ f a y, Name E W f a y → ∀ h b z, Name E W h b z →
      (y = z ↔ Atom E p l F Eq f a h b) ∧ (E y z ↔ Atom E p l F E f a h b))
    (normal : ∀ x, E x S → setIncl E x φ → ∃ h a, Rep E P l φ h a ∧
      Name E W h a x ∧ ∀ i y, graphValue E h i y → setIncl E y l) :
    ∀ x, E x S → setIncl E x φ → E x N := by
  have fn' : E f N := by
    refine (share f tab ?_).mp hf
    intro i y v
    have hi := (tab.1.1 i).mpr ⟨y,v⟩
    rw [unique tab v (identity i hi)]
    exact ord.1 i hi
  intro x hx sub
  obtain ⟨h,a,⟨hh,gh,ha⟩,name,small⟩ := normal x hx sub
  exact recoverSubset Z frag hp hg fn' (frag.1 _ hr _ ha)
    ((share h gh small).mp hh) hr sub seeds name atom

section Normalize
variable {P S k φ W L : M}

private def Trim (E : M → M → Prop) (k f h : M) :=
  ∀ i x y, graphValue E f i x → graphValue E h i y → ∀ t, E t y ↔ E t k ∧ E t x

private theorem trimFormula : Uniform.Express.{u} (fun _ r (s : Fin 3 → _) =>
    Trim r (s 0) (s 1) (s 2)) := by
  unfold Trim
  repeat' first | apply Uniform.mem | apply Uniform.val | apply Uniform.conj
                | apply Uniform.equiv | apply Uniform.imp | apply Uniform.all

private theorem trimFunction (frag : Fragment E (fun x => E x P) P k)
    (a f : {x // E x P}) (ak : a.val = k) (tab : graphOn (RelN E P) f a) :
    ∃ h, graphOn (RelN E P) h a ∧ Trim (RelN E P) a f h := by
  obtain ⟨_,_,_,hk,ins,sep⟩ := frag
  let X := {x // E x P}
  let _ : Nonempty X := ⟨a⟩
  let r := RelN E P
  let T := fun (i y : X) => ∃ x, graphValue r f i x ∧ ∀ t, r t y ↔ r t a ∧ r t x
  have defn : Def₂ r T := by
    intro α i y
    unfold T
    repeat' first | apply graphC | apply D.mem | apply memC | apply iffD | apply D.and
                  | apply D.ex | apply D.all
  have total (i : X) (hi : r i a) : ∃ y, T i y := by
    obtain ⟨x,hx⟩ := (tab.1.1 _).mp hi
    obtain ⟨y,hy⟩ := (separationSemantics r (Core.mem none (some (0 : Fin 1)))).mp
      (sep _ _) a ![x]
    exact ⟨y,x,hx,hy⟩
  obtain ⟨n,p,v,eq⟩ := Reflection.D.binary (R := T) (defn true false)
  have inst : CopyCut.Instances r a := (show (⟨k,hk⟩ : X) = a from Subtype.ext ak.symm) ▸ ins
  obtain ⟨h,gh,val⟩ := (inst n p v).2 (fun i hi => by
    obtain ⟨y,hy⟩ := total i hi
    exact ⟨y,(eq i y).mpr hy⟩)
  refine ⟨h,gh,?_⟩
  intro i x y vx vy
  obtain ⟨z,vz,hz⟩ := val i ((tab.1.1 i).mpr ⟨x,vx⟩)
  obtain ⟨w,vw,spec⟩ := (eq _ _).mp hz
  rw [unique gh vy vz,unique tab vx vw]
  exact spec

/-- The evaluation property is required only for named representatives,
and the embedding need only transfer ordinary formulas here. -/
theorem normalize [Nonempty M] (Z : modelsZF E)
    (frag : Fragment E (fun x => E x P) P k)
    (tr : Core.transSet E S) (em : Embedding E I P S L) (el : Instances E P S L)
    {j : M} (hj : graphValue E L k j) (bound : setIncl E φ j)
    (cover : ∀ x, E x S → ∃ f a, Rep E P k φ f a ∧ Name E W f a x)
    (eval : ∀ f a v, Rep E P k φ f a → graphValue E L f v →
      ∀ x, Name E W f a x ↔ graphValue E v a x)
    (total : ∀ f a, Rep E P k φ f a → ∃ y, Name E W f a y) :
    ∀ x, E x S → setIncl E x φ → ∃ h a, Rep E P k φ h a ∧
      Name E W h a x ∧ ∀ i y, graphValue E h i y → setIncl E y k := by
  intro x hx sub
  obtain ⟨f,a,rep,name⟩ := cover x hx
  obtain ⟨v,hv⟩ := (em.1.1.1.1 f).mp rep.1
  let k' : {x // E x P} := ⟨k,(em.1.1.1.1 k).mpr ⟨j,hj⟩⟩
  let f' : {x // E x P} := ⟨f,rep.1⟩
  let j' : {x // E x S} := ⟨j,em.1.2 _ _ hj⟩
  let v' : {x // E x S} := ⟨v,em.1.2 _ _ hv⟩
  let _ : Nonempty {x // E x P} := ⟨k'⟩
  let _ : Nonempty {x // E x S} := ⟨j'⟩
  have gf := (Absolute.graphIff (down frag.1) f' k').mpr rep.2.1
  obtain ⟨h,gh,trim⟩ := trimFunction frag k' f' rfl gf
  have rh : Rep E P k φ h.val a :=
    ⟨h.property,(Absolute.graphIff (down frag.1) h k').mp gh,rep.2.2⟩
  obtain ⟨w,hw⟩ := (em.1.1.1.1 h.val).mp h.property
  let w' : {x // E x S} := ⟨w,em.1.2 _ _ hw⟩
  obtain ⟨p,hp⟩ := trimFormula.{u}
  have move := el 3 p ![k',f',h] ![j',v',w'] (by
    intro i
    fin_cases i
    · exact hj
    · exact hv
    · exact hw)
  have after : Trim (RelN E S) j' v' w' := (hp _ (RelN E S) ![j',v',w']).mp
    (move.mp ((hp _ (RelN E P) ![k',f',h]).mpr trim))
  obtain ⟨y,hy⟩ := total _ _ rh
  have vy := (eval _ _ _ rh hw y).mp hy
  have vx := (eval _ _ _ rep hv x).mp name
  have va := (inside tr v'.property vx).1
  have ys := (inside tr w'.property vy).2
  have eq := after ⟨a,va⟩ ⟨x,hx⟩ ⟨y,ys⟩ ((valueAbs tr _ _ _).mpr vx)
    ((valueAbs tr _ _ _).mpr vy)
  have eq' : y = x := by
    apply (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl)))
    intro t
    exact ⟨fun ty => ((eq ⟨t,tr _ ys _ ty⟩).mp ty).2,
      fun tx => (eq ⟨t,tr _ hx _ tx⟩).mpr ⟨bound _ (sub _ tx),tx⟩⟩
  refine ⟨h.val,a,rh,eq' ▸ hy,?_⟩
  intro i z vz
  obtain ⟨ip,zp⟩ := inside frag.1 h.property vz
  obtain ⟨b,vb⟩ := (gf.1.1 ⟨i,ip⟩).mp ((rh.2.1.1.1 i).mpr ⟨_,vz⟩)
  have test := trim ⟨i,ip⟩ b ⟨z,zp⟩ vb ((valueAbs frag.1 _ _ _).mpr vz)
  exact fun t ht => ((test ⟨t,frag.1 _ zp _ ht⟩).mp ht).1
end Normalize

section Evaluation
variable {N P S k φ F W L : M}

theorem identityGraph (frag : Fragment E (fun x => E x P) P k) :
    ∃ f, E f P ∧ graphOn E f k ∧ ∀ i, E i k → graphValue E f i i := by
  obtain ⟨tr,_,_,hk,ins,_⟩ := frag
  let a : {x // E x P} := ⟨k,hk⟩
  let _ : Nonempty {x // E x P} := ⟨a⟩
  let p : BinaryForm (Fin 0) := Core.eq none (some none)
  obtain ⟨f,g,h⟩ := (ins 0 p Fin.elim0).2 (fun i _ => ⟨i,rfl⟩)
  refine ⟨f.val,f.property,(Absolute.graphIff (down tr) f a).mp g,?_⟩
  intro i hi
  let x : {x // E x P} := ⟨i,tr _ hk _ hi⟩
  obtain ⟨y,v,e⟩ := h x hi
  change y = x at e
  subst y
  exact (valueAbs tr f x x).mp v

private theorem moveGraph {P S L k j f h : M} (tp : Core.transSet E P)
    (ts : Core.transSet E S) (em : Embedding E I P S L) (el : Instances E P S L)
    (hk : graphValue E L k j) (hf : graphValue E L f h) (tab : graphOn E f k) :
    graphOn E h j ∧ ((∀ i, E i k → graphValue E f i i) → ∀ i, E i j → graphValue E h i i) := by
  let a : {x // E x P} := ⟨k,(em.1.1.1.1 _).mpr ⟨j,hk⟩⟩
  let b : {x // E x P} := ⟨f,(em.1.1.1.1 _).mpr ⟨h,hf⟩⟩
  let c : {x // E x S} := ⟨j,em.1.2 _ _ hk⟩
  let d : {x // E x S} := ⟨h,em.1.2 _ _ hf⟩
  let _ : Nonempty {x // E x P} := ⟨a⟩
  let _ : Nonempty {x // E x S} := ⟨c⟩
  have move (q : TupleForm 2) := el 2 q ![a,b] ![c,d] (by
    intro i
    fin_cases i
    · exact hk
    · exact hf)
  obtain ⟨q,hq⟩ := Uniform.fn.{u} (1 : Fin 2) 0
  refine ⟨(Absolute.graphIff (down ts) d c).mp ((hq _ (RelN E S) ![c,d]).mp
    ((move q).mp ((hq _ (RelN E P) ![a,b]).mpr ((Absolute.graphIff (down tp) b a).mpr tab)))),?_⟩
  have form : Uniform.Express.{u} (fun _ r (v : Fin 2 → _) =>
      ∀ i, r i (v 0) → graphValue r (v 1) i i) := by
    apply Uniform.all
    apply Uniform.imp
    · apply Uniform.mem
    · apply Uniform.val
  obtain ⟨u,hu⟩ := form
  intro id i hi
  have before := (hu _ (RelN E P) ![a,b]).mpr
    (fun x hx => (valueAbs tp b x x).mpr (id _ hx))
  have after := (hu _ (RelN E S) ![c,d]).mp ((move u).mp before)
  let x : {x // E x S} := ⟨i,ts _ c.property _ hi⟩
  exact (valueAbs ts d x x).mp (after x hi)

theorem nameFacts [Nonempty M] (Z : modelsZF E)
    (col : InternalIteration.Collapse E P k φ F W) :
    (∀ f a, Rep E P k φ f a → ∃ x, Name E W f a x) ∧
    (∀ f a x, Name E W f a x → Rep E P k φ f a) := by
  obtain ⟨_,_,_,_,dom,tab,_⟩ := col
  constructor
  · intro f a h
    obtain ⟨z,hz⟩ := (pairExists E Z f a).exists
    obtain ⟨x,v⟩ := (tab.1.1 z).mp ((dom z).mpr ⟨f,a,h,hz⟩)
    exact ⟨x,z,hz,v⟩
  · rintro f a x ⟨z,p,v⟩
    obtain ⟨u,b,h,q⟩ := (dom z).mp ((tab.1.1 z).mpr ⟨x,v⟩)
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique p q
    exact h

/-- Evaluation identifies the seeds and bounds the support by the
image of the critical point. The calculations take place in V. -/
theorem seedBounds [Nonempty M] (Z : modelsZF E)
    (frag : Fragment E (fun x => E x P) P k)
    (tr : Core.transSet E S) (em : Embedding E I P S L) (el : Instances E P S L)
    (col : InternalIteration.Collapse E P k φ F W)
    (eval : ∀ f a v, Rep E P k φ f a → graphValue E L f v →
      ∀ x, Name E W f a x ↔ graphValue E v a x) :
    (∃ j, graphValue E L k j ∧ setIncl E φ j) ∧
    ∃ f, E f P ∧ graphOn E f k ∧ (∀ i, E i k → graphValue E f i i) ∧
      ∀ b, E b φ → Name E W f b b := by
  obtain ⟨f,hf,tab,id⟩ := identityGraph frag
  obtain ⟨j,hj⟩ := (em.1.1.1.1 k).mp frag.2.2.2.choose
  obtain ⟨v,hv⟩ := (em.1.1.1.1 f).mp hf
  obtain ⟨gv,idv⟩ := moveGraph frag.1 tr em el hj hv tab
  have sub : setIncl E φ j := by
    intro b hb
    have rep : Rep E P k φ f b := ⟨hf,tab,hb⟩
    obtain ⟨x,hx⟩ := (nameFacts Z col).1 _ _ rep
    exact (gv.1.1 b).mpr ⟨x,(eval _ _ _ rep hv x).mp hx⟩
  exact ⟨⟨j,hj,sub⟩,f,hf,tab,id,fun b hb =>
    (eval f b _ ⟨hf,tab,hb⟩ hv b).mpr (idv id _ (sub b hb))⟩

theorem subsetTransfer [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (supplier : Fragment E (fun x => E x N) N k)
    (parent : Fragment E (fun x => E x P) P k)
    (legal : Legal E (fun x => E x N) (fun x => E x P) o k φ F)
    (share : ∀ f, graphOn E f k → (∀ i y, graphValue E f i y → setIncl E y k) →
      (E f P ↔ E f N))
    (col : InternalIteration.Collapse E P k φ F W)
    (rangeEq : Core.transSet E S ∧ ∀ x, E x S ↔ ∃ f a, Name E W f a x)
    (em : Embedding E I P S L) (el : Instances E P S L)
    (eval : ∀ f a v, Rep E P k φ f a → graphValue E L f v →
      ∀ x, Name E W f a x ↔ graphValue E v a x)
    {p : M} (hp : E p N)
    (atom : ∀ f a y, Name E W f a y → ∀ h b z, Name E W h b z →
      (y = z ↔ Atom E p k F Eq f a h b) ∧ (E y z ↔ Atom E p k F E f a h b)) :
    ∀ x, E x S → setIncl E x φ → E x N := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  obtain ⟨⟨j,hj,bound⟩,f,hf,tab,id,seeds⟩ :=
    seedBounds zf parent rangeEq.1 em el col eval
  obtain ⟨total,valid⟩ := nameFacts zf col
  obtain ⟨_,_,code,_⟩ := col
  apply transferNormalized Z supplier hp legal.2.2.1 legal.2.1 code.1 share hf tab id seeds atom
  apply normalize zf parent rangeEq.1 em el hj bound _ eval total
  intro x hx
  obtain ⟨h,a,nh⟩ := (rangeEq.2 x).mp hx
  exact ⟨h,a,valid _ _ _ nh,nh⟩
end Evaluation

/-- The chosen graph need not be unique outside the square of the
support. On that square, order and surjectivity determine the codes. -/
private theorem beforeBelow {a x y b c : M} (tr : Core.transSet E a)
    (hx : E x a) (hy : E y a) (before : PreExtender.PairBefore E b c x y) :
    E b a ∧ E c a := by
  obtain ⟨s,t,hs,ht,h⟩ := before
  have ta : E t a := ht.elim (fun e => e.1.symm ▸ hx) (fun e => e.1.symm ▸ hy)
  have sa : E s a := h.elim (tr _ ta _) (fun e => e.1.symm ▸ ta)
  rcases hs with ⟨rfl,rfl|lt⟩|⟨rfl,lt⟩
  · exact ⟨sa,sa⟩
  · exact ⟨sa,tr _ sa _ lt⟩
  · exact ⟨tr _ sa _ lt,sa⟩

theorem codingExtension [Nonempty M] (Z : modelsZF E) {p q a A : M}
    (hp : Coding E p a) (hq : Coding E q A) (sub : setIncl E a A) :
    ∀ x y z, E x a → E y a → Pair E p x y z → Pair E q x y z := by
  let bad := fun z => ∃ x y, E x a ∧ E y a ∧ Pair E p x y z ∧ ¬ Pair E q x y z
  have defn : D E (fun s : Unit → M => bad (s ())) := by
    unfold bad
    have pair {α : Type} (b : M) (x y z : α) :
        D E (fun s => Pair E b (s x) (s y) (s z)) := joinD E b x y z
    repeat' first | apply pair | apply memC | apply D.ex | apply D.and | apply D.neg
  intro i j m hi hj hm
  by_contra ne
  obtain ⟨z,hz,⟨x,y,hx,hy,u,no⟩,least⟩ :=
    minimal Z a bad defn ⟨m,hp.2.2.2.1 _ _ _ hi hj hm,i,j,hi,hj,hm,ne⟩
  obtain ⟨w,v⟩ := (hq.2.1 x y (sub _ hx) (sub _ hy)).exists
  have hw := hq.2.2.2.1 _ _ _ (sub _ hx) (sub _ hy) v
  have prev (b c d) (hb : E b a) (hc : E c a) (hd : E d z) (h : Pair E p b c d) :
      Pair E q b c d := Classical.byContradiction fun fail =>
    least d hd (hp.1.1 z hz d hd) ⟨b,c,hb,hc,h,fail⟩
  rcases hq.1.2.2.2.1 z (sub _ hz) w hw with rfl|lt|lt
  · exact no v
  · obtain ⟨b,c,hB,hC,qz⟩ := hq.2.2.1 z (sub _ hz)
    have before := (hq.2.2.2.2 _ _ _ _ _ _ hB hC (sub _ hx) (sub _ hy) qz v).2.mp lt
    have ⟨hb,hc⟩ := beforeBelow hp.1.1 hx hy before
    obtain ⟨d,pd⟩ := (hp.2.1 _ _ hb hc).exists
    have dz := (hp.2.2.2.2 _ _ _ _ _ _ hb hc hx hy pd u).2.mpr
      before
    have eq := (hq.2.1 b c hB hC).unique (prev b c d hb hc dz pd) qz
    exact hp.1.2.2.1 z hz (eq ▸ dz)
  · obtain ⟨b,c,hb,hc,pw⟩ := hp.2.2.1 w (hp.1.1 _ hz _ lt)
    have qw := prev b c w hb hc lt pw
    have ww := (hq.2.2.2.2 _ _ _ _ _ _ (sub _ hb) (sub _ hc) (sub _ hx) (sub _ hy) qw v).2.mpr
      ((hp.2.2.2.2 _ _ _ _ _ _ hb hc hx hy pw u).2.mp lt)
    exact hq.1.2.2.1 w hw ww

theorem codingAgreement [Nonempty M] (Z : modelsZF E) {p q a : M}
    (hp : Coding E p a) (hq : Coding E q a) :
    ∀ x y z, E x a → E y a → Pair E p x y z → Pair E q x y z :=
  codingExtension Z hp hq (fun _ => id)

theorem codingInitial [Nonempty M] (Z : modelsZF E) {p q a A : M}
    (hp : Coding E p a) (hq : Coding E q A) (sub : setIncl E a A) :
    Coding E q a := by
  have ext := codingExtension Z hp hq sub
  refine ⟨hp.1,fun x y hx hy => hq.2.1 _ _ (sub _ hx) (sub _ hy),?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,v⟩ := hp.2.2.1 _ hz
    exact ⟨x,y,hx,hy,ext _ _ _ hx hy v⟩
  · intro x y z hx hy vz
    obtain ⟨w,vw⟩ := (hp.2.1 _ _ hx hy).exists
    rw [(hq.2.1 _ _ (sub _ hx) (sub _ hy)).unique vz (ext _ _ _ hx hy vw)]
    exact hp.2.2.2.1 _ _ _ hx hy vw
  · exact fun _ _ _ _ _ _ hx hy hb hc => hq.2.2.2.2 _ _ _ _ _ _
      (sub _ hx) (sub _ hy) (sub _ hb) (sub _ hc)

private theorem atomChange [Nonempty M] (Z : modelsZF E) {p q k r g f a h b : M}
    (hp : Coding E p k) (hp' : Coding E p r) (hq : Coding E q k) (hq' : Coding E q r)
    (ha : E a r) (hb : E b r) (R : M → M → Prop) :
    Atom E p k g R f a h b → Atom E q k g R f a h b := by
  rintro ⟨X,Y,z,v,pair,m,bin⟩
  exact ⟨X,Y,z,v,codingAgreement Z hp' hq' _ _ _ ha hb pair,m,
    fun i j w hi hj hw => bin i j w hi hj (codingAgreement Z hq hp _ _ _ hi hj hw)⟩

theorem collapseTests [Nonempty M] (Z : modelsZF E) {P k r g W p : M}
    (col : InternalIteration.Collapse E P k r g W)
    (hpk : Coding E p k) (hpr : Coding E p r) :
    ∀ f a x, Name E W f a x → ∀ h b y, Name E W h b y →
      (x = y ↔ Atom E p k g Eq f a h b) ∧ (E x y ↔ Atom E p k g E f a h b) := by
  have valid := (nameFacts Z col).2
  obtain ⟨q,_,hqk,hqr,_,_,tests⟩ := col
  intro f a x fx h b y hy
  have ha := (valid _ _ _ fx).2.2
  have hb := (valid _ _ _ hy).2.2
  have e (R : M → M → Prop) : Atom E q k g R f a h b ↔ Atom E p k g R f a h b :=
    ⟨atomChange Z hqk hqr hpk hpr ha hb R,atomChange Z hpk hpr hqk hqr ha hb R⟩
  obtain ⟨eq,mem⟩ := (tests _ _ _ fx).1 _ _ _ hy
  exact ⟨eq.trans (e Eq),mem.trans (e E)⟩

section Closure
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {N P S k φ F W L : M}

theorem seedList [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (tn : Core.transSet E N) (ts : Core.transSet E S)
    (cl : Closed E o N) (inac : Inaccessible E (fun x => E x N) o φ)
    (common : ∃ X, Common E N S φ X) {g : M} (hg : Into E g o φ) : E g S := by
  obtain ⟨X,left,right⟩ := common
  have gn := cl g ⟨hg.1,fun i y v => tn _ left.1 _ (hg.2 i y v)⟩
  have lim := inaccessibleLimit Z ho tn cl left.1 inac
  obtain ⟨b,hb,small⟩ := inac.2.2.1 o g inac.2.1 gn hg
  have bound : ∃ d, E d φ ∧ setIncl E o d ∧ setIncl E b d := by
    rcases inac.1.2.2.2.1 o inac.2.1 b hb with e|lt|gt
    · subst b
      exact ⟨o,hb,fun _ => id,fun _ => id⟩
    · exact ⟨b,hb,(ordMember inac.1 hb).1 _ lt,fun _ => id⟩
    · exact ⟨o,inac.2.1,fun _ => id,(ordMember inac.1 inac.2.1).1 _ gt⟩
  obtain ⟨d,hd,od,bd⟩ := bound
  exact ts X right.2.1 g (smallGraph Z tn left lim hd gn hg.1 od
    (fun i y v => (ordMember inac.1 hd).1 y (bd y (small.2 i y v))))

/-- The graph of the embedding is a parameter of the internal induction. -/
theorem fixesNaturals [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (tp : Core.transSet E P) (ts : Core.transSet E S) (op : E o P)
    (em : Embedding E I P S L) (el : Instances E P S L) :
    ∀ i, E i o → graphValue E L i i := by
  have eq {a b : M} := (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl))) a b
  have empty : Uniform.Express.{u} (fun _ r (s : Fin 1 → _) => InternalIteration.Zero r (s 0)) := by
    unfold InternalIteration.Zero
    apply Uniform.all
    apply Uniform.neg
    apply Uniform.mem
  have next : Uniform.Express.{u} (fun _ r (s : Fin 2 → _) => Next r (s 0) (s 1)) := by
    unfold Next
    repeat' first | apply Uniform.mem | apply Uniform.eqn | apply Uniform.disj
                  | apply Uniform.equiv | apply Uniform.all
  intro i hi
  by_contra fail
  obtain ⟨n,hn,no,least⟩ := minimal Z o (fun x => ¬ graphValue E L x x)
    (graphC E L () ()).neg ⟨i,hi,fail⟩
  have np := tp _ op _ hn
  obtain ⟨m,v⟩ := (em.1.1.1.1 _).mp np
  let a : {x // E x P} := ⟨n,np⟩
  let b : {x // E x S} := ⟨m,em.1.2 _ _ v⟩
  let _ : Nonempty {x // E x P} := ⟨a⟩
  let _ : Nonempty {x // E x S} := ⟨b⟩
  suffices e : m = n from no (e ▸ v)
  rcases ((omegaOrder E Z o ho).2 n hn).2.2.1 with z|⟨j,hj,s⟩
  · obtain ⟨p,hp⟩ := empty
    have mv := el 1 p (fun _ => a) (fun _ => b) (fun _ => v)
    have mb := (zeroAbs ts b).mp ((hp _ (RelN E S) (fun _ => b)).mp
      (mv.mp ((hp _ (RelN E P) (fun _ => a)).mpr ((zeroAbs tp a).mpr z))))
    exact eq fun x => iff_of_false (mb x) (z x)
  · have fix : graphValue E L j j := Classical.byContradiction
      (least j ((s j).mpr (.inr rfl)) hj)
    let c : {x // E x P} := ⟨j,tp _ op _ hj⟩
    let d : {x // E x S} := ⟨j,em.1.2 _ _ fix⟩
    obtain ⟨p,hp⟩ := next
    have mv := el 2 p ![c,a] ![d,b] (by intro x; fin_cases x; exact fix; exact v)
    have st := (hp _ (RelN E S) ![d,b]).mp
      (mv.mp ((hp _ (RelN E P) ![c,a]).mpr (nextDown (x := c) (y := a) s)))
    have mb := Absolute.nextUp (down ts) (i := d) (j := b) st
    exact eq fun x => (mb x).trans (s x).symm

/-- Choice on the critical point suffices also for any smaller
domain in the fragment. Use a dummy value on the complement. -/
private theorem selectBelow {d : M} (frag : Fragment E (fun x => E x S) S k)
    (hd : E d S) (lt : setIncl E d k)
    {R : {x // E x S} → {x // E x S} → Prop}
    (defn : let _ : Nonempty {x // E x S} := ⟨⟨d,hd⟩⟩
      Def₂ (RelN E S) R)
    (total : ∀ i, E i.val d → ∃ y, R i y) :
    ∃ h, E h S ∧ graphOn E h d ∧ ∀ i, E i.val d → ∃ y, graphValue E h i.val y.val ∧ R i y := by
  let X := {x // E x S}
  let a : X := ⟨d,hd⟩
  let _ : Nonempty X := ⟨a⟩
  let r := RelN E S
  obtain ⟨hk,ins,_⟩ := frag.2.2.2
  let b : X := ⟨k,hk⟩
  let T := fun i y => r i a → R i y
  have dt : Def₂ r T := by
    intro α x y
    exact (memC r x a).imp (defn x y)
  obtain ⟨n,p,v,e⟩ := Reflection.D.binary (R := T) (dt true false)
  obtain ⟨f,g,chosen⟩ := (ins n p v).2 (by
    intro i _
    by_cases h : r i a
    · obtain ⟨y,hy⟩ := total i h
      exact ⟨y,(e _ _).mpr (fun _ => hy)⟩
    · exact ⟨a,(e _ _).mpr (fun u => (h u).elim)⟩)
  have gf := (Absolute.graphIff (down frag.1) f b).mp g
  obtain ⟨h,hs,rest⟩ := restrictionIn frag f.property hd
  have spec (i y) : graphValue E h i y ↔ E i d ∧ graphValue E f.val i y := by
    constructor
    · rintro ⟨z,hz,q⟩
      obtain ⟨hz',j,hj,u,q'⟩ := (rest z).mp hz
      exact ⟨(ChangeBase.pairUnique q' q).1 ▸ hj,z,hz',q⟩
    · rintro ⟨hi,z,hz,q⟩
      exact ⟨z,(rest z).mpr ⟨hz,i,hi,y,q⟩,q⟩
  have all (i) (hi : E i d) : ∃! y, graphValue E h i y := by
    obtain ⟨y,hy,u⟩ := gf.1.2 i (lt i hi)
    exact ⟨y,(spec i y).mpr ⟨hi,hy⟩,fun z hz => u z ((spec i z).mp hz).2⟩
  refine ⟨h,hs,⟨⟨fun i => ⟨fun hi => (all i hi).exists,?_⟩,all⟩,
    fun z hz => ((rest z).mp hz).2⟩,?_⟩
  · rintro ⟨y,v⟩
    exact ((spec i y).mp v).1
  · intro i hi
    obtain ⟨y,hy,u⟩ := chosen i (lt _ hi)
    exact ⟨y,(spec _ _).mpr ⟨hi,(valueAbs frag.1 _ _ _).mp hy⟩,(e i y).mp u hi⟩

private theorem lists [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    {u : M} (hu : Into E u o S) (col : InternalIteration.Collapse E P k φ F W)
    (cover : ∀ x, E x S ↔ ∃ f a, Name E W f a x) :
    ∃ g h, Into E g o P ∧ Into E h o φ ∧
      ∀ i, E i o → ∃ f a x, graphValue E g i f ∧ graphValue E h i a ∧
        graphValue E u i x ∧ Name E W f a x := by
  have valid := (nameFacts (E := E) (fun p h => Z p (.inr h)) col).2
  let R := fun i f => ∃ a x, graphValue E u i x ∧ Name E W f a x
  have dr : Def₂ E R := by
    intro α i y
    unfold R Name
    repeat' first | apply pairD | apply graphC | apply D.ex | apply D.and
  obtain ⟨g,gg,gsel⟩ := D01_09b1.Internal.selectGraph Z o R dr (by
    intro i hi
    obtain ⟨x,hx⟩ := (hu.1.1.1 i).mp hi
    obtain ⟨f,a,v⟩ := (cover x).mp (hu.2 i x hx)
    exact ⟨f,a,x,hx,v⟩)
  let T := fun i a => ∃ f x, graphValue E g i f ∧ graphValue E u i x ∧ Name E W f a x
  have dt : Def₂ E T := by
    intro α i y
    unfold T Name
    repeat' first | apply pairD | apply graphC | apply D.ex | apply D.and
  obtain ⟨h,gh,hsel⟩ := D01_09b1.Internal.selectGraph Z o T dt (by
    intro i hi
    obtain ⟨f,v,a,x,w,q⟩ := gsel i hi
    exact ⟨a,f,x,v,w,q⟩)
  refine ⟨g,h,⟨gg,?_⟩,⟨gh,?_⟩,?_⟩
  · intro i f v
    obtain ⟨f',v',a,x,_,q⟩ := gsel i ((gg.1.1 i).mpr ⟨_,v⟩)
    rw [unique gg v v']
    exact (valid _ _ _ q).1
  · intro i a v
    obtain ⟨a',v',f,x,_,_,q⟩ := hsel i ((gh.1.1 i).mpr ⟨_,v⟩)
    rw [unique gh v v']
    exact (valid _ _ _ q).2.2
  · intro i hi
    obtain ⟨a,v,f,x,w,z,q⟩ := hsel i hi
    exact ⟨f,a,x,w,v,z,q⟩

/-- Countable closure of the transitive range of a realized ultrapower.
Select representatives in V, move the function list, then evaluate
pointwise against the seed list by local Choice in S. -/
theorem closedRange [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o)
    (tn : Core.transSet E N) (cn : Closed E o N) (cp : Closed E o P) (op : E o P)
    (parent : Fragment E (fun x => E x P) P k)
    (legal : Legal E (fun x => E x N) (fun x => E x P) o k φ F)
    (col : InternalIteration.Collapse E P k φ F W)
    (rangeEq : Core.transSet E S ∧ ∀ x, E x S ↔ ∃ f a, Name E W f a x)
    (em : Embedding E I P S L) (el : Instances E P S L)
    (eval : ∀ f a v, Rep E P k φ f a → graphValue E L f v →
      ∀ x, Name E W f a x ↔ graphValue E v a x)
    (common : ∃ X, Common E N S φ X) :
    Closed E o S := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  have tp := parent.1
  have ts := rangeEq.1
  have inac := legal.2.2.2.2.2.2.1
  obtain ⟨⟨j,hj,bound⟩,_⟩ := seedBounds zf parent ts em el col eval
  have fix := fixesOmega zf ho tp ts op em el
  have os := em.1.2 _ _ fix
  have oj : setIncl E o j := fun i hi => bound i (inac.1.1 _ inac.2.1 _ hi)
  have frag := embeddingFragment ts em.1 el hj parent
  intro u hu
  obtain ⟨g,h,gg,gh,sel⟩ := lists Z hu col rangeEq.2
  have hs := seedList Z ho tn ts cn inac common gh
  obtain ⟨G,mv⟩ := (em.1.1.1.1 _).mp (cp _ gg)
  have gG := (moveGraph tp ts em el fix mv gg.1).1
  let T := {x // E x S}
  let _ : Nonempty T := ⟨⟨o,os⟩⟩
  let r := RelN E S
  let H : T := ⟨h,hs⟩
  let B : T := ⟨G,em.1.2 _ _ mv⟩
  let R := fun (i y : T) => ∃ v a, graphValue r B i v ∧ graphValue r H i a ∧ graphValue r v a y
  have defn : Def₂ r R := by
    intro α i y
    unfold R
    repeat' first | apply graphC | apply graphD | apply D.ex | apply D.and
  have run (i) (hi : E i o) :
      ∃ v a x, graphValue E G i v ∧ graphValue E h i a ∧ graphValue E u i x ∧
        graphValue E v a x ∧ ∃ d, graphOn E v d := by
    obtain ⟨f,a,x,vf,va,vx,nm⟩ := sel i hi
    have rep := (nameFacts zf col).2 _ _ _ nm
    obtain ⟨v,lv⟩ := (em.1.1.1.1 _).mp rep.1
    have ii := fixesNaturals zf ho tp ts op em el i hi
    let x₀ : {x // E x P} := ⟨g,cp _ gg⟩
    let x₁ : {x // E x P} := ⟨i,tp _ op _ hi⟩
    let x₂ : {x // E x P} := ⟨f,rep.1⟩
    let y₁ : T := ⟨i,ts _ os _ hi⟩
    let y₂ : T := ⟨v,em.1.2 _ _ lv⟩
    let _ : Nonempty {x // E x P} := ⟨x₀⟩
    have e := el 3 (Core.eval 0 1 2) ![x₀,x₁,x₂] ![B,y₁,y₂] (by
      intro m
      fin_cases m
      · exact mv
      · exact ii
      · exact lv)
    have upper := (graphFormulas (RelN E P) ![x₀,x₁,x₂] 0 1 2).2.1.mpr
      ((valueAbs tp x₀ x₁ x₂).mpr vf)
    have lower := (graphFormulas r ![B,y₁,y₂] 0 1 2).2.1.mp (e.mp upper)
    exact ⟨v,a,x,(valueAbs ts B y₁ y₂).mp lower,va,vx,(eval _ _ _ rep lv x).mp nm,
      j,(moveGraph tp ts em el hj lv rep.2.1).1⟩
  obtain ⟨w,ws,gw,vals⟩ := selectBelow frag os oj (R := R) defn (by
    intro i hi
    obtain ⟨v,a,x,hv,ha,hx,val,_⟩ := run i.val hi
    exact ⟨⟨x,hu.2 _ _ hx⟩,⟨v,(inside ts B.property hv).2⟩,⟨a,(inside ts hs ha).2⟩,
      (valueAbs ts _ _ _).mpr hv,(valueAbs ts _ _ _).mpr ha,(valueAbs ts _ _ _).mpr val⟩)
  have eq : u = w := by
    apply graphExt zf hu.1 gw
    intro i y
    by_cases hi : E i o
    · obtain ⟨v,a,x,hv,ha,hx,val,d,gv⟩ := run i hi
      obtain ⟨z,hz,v',a',hv',ha',val'⟩ := vals ⟨i,ts _ os _ hi⟩ hi
      have same := (valueAbs ts _ _ _).mp val'
      rw [unique gG ((valueAbs ts _ _ _).mp hv') hv,
        unique gh.1 ((valueAbs ts _ _ _).mp ha') ha] at same
      have e := unique gv same val
      have wx : graphValue E w i x := e ▸ hz
      exact ⟨fun h => unique hu.1 hx h ▸ wx,fun h => unique gw wx h ▸ hx⟩
    · exact iff_of_false (fun h => hi ((hu.1.1.1 i).mpr ⟨_,h⟩))
        (fun h => hi ((gw.1.1 i).mpr ⟨_,h⟩))
  exact eq.symm ▸ ws
end Closure

/-- The comparison, legality and ambient completeness follow from
the history alone. Once a collapse with the constant embedding and
evaluation is constructed, the subset assertion follows immediately.
Closure additionally uses agreement below the support. -/
theorem copyInputs [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    {t D i j b k r g P σ β A C U J γ B Y Z' O d Q G X M' N P' s π : M}
    (data : Data E I t D) (hist : History E I t D i P σ)
    (hi : E i o) (hj : Next E i j) (act : Active E t i b k r g)
    (ra : Row E D i β A C U J) (rb : Row E D b γ B Y Z' O)
    (rq : Row E D j d Q G X M')
    (hn : graphValue E P i N) (hp : graphValue E P b P')
    (hs : graphValue E σ i s) (hπ : graphValue E σ b π) :
    StepData E I k r g β A B d Q C U J ∧
      ∃ l φ F, Compared E I A B k r g N P' s π l φ F ∧
        Legal E (fun x => E x N) (fun x => E x P') o l φ F ∧
        E o P' ∧
        (∀ f, graphOn E f l → (∀ i y, graphValue E f i y → setIncl E y l) →
          (E f P' ↔ E f N)) ∧
        (∃ p, E p N ∧ Coding E p l ∧ Coding E p φ ∧
          Preserves E (fun x => E x N) o p l φ F ∧ Complete E (fun _ => True) o p l φ F) ∧
        ∀ W S L, InternalIteration.Collapse E P' l φ F W →
          (Core.transSet E S ∧ ∀ x, E x S ↔ ∃ f a, Name E W f a x) →
          Embedding E I P' S L →
          (∀ f a v, Rep E P' l φ f a → graphValue E L f v →
            ∀ x, Name E W f a x ↔ graphValue E v a x) →
          (∀ x, E x S → setIncl E x φ → E x N) ∧
          ((∃ V, Common E N S φ V) → Closed E o S) := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  obtain ⟨step,l,φ,F,c⟩ := prepareCopy Z ho inst data hist hi hj act ra rb rq hn hp hs hπ
  have legal := moveLegal Z ho step.supplier.1 (inst _ _ _ c.supplier.2.2.1) step.legal c
  have share := shareFunctions Z ho inst data hist hi act rb hn hp hs hπ c
  have hb : E b o := (parentLe data hi act).elim
    ((omegaOrder E zf o ho).1 i hi b) (fun h => h.symm ▸ hi)
  obtain ⟨a,m,u,e,_,_,_,_,_,active,_⟩ := data.rows b hb
  obtain ⟨tb,ub,inac⟩ := supportAt zf ho data hb active rb
  have em := c.parent.2.2.1
  have op := em.1.2 o o (fixesOmega zf ho tb c.parent.1 (tb _ ub _ inac.2.1)
    em (inst _ _ _ em))
  obtain ⟨p,pn,pk,pr,pres,comp,_⟩ := legal.2.2.2.2.2.2.2
  refine ⟨step,l,φ,F,c,legal,op,share,⟨p,pn,pk,pr,pres,
    ambientComplete c.supplier.1 c.supplier.2.1 legal.2.1 legal.2.2.1 comp⟩,?_⟩
  intro W S L col rang lower eval
  have el := inst _ _ _ lower
  exact ⟨subsetTransfer Z c.first c.second legal share col rang lower el eval pn
      (collapseTests zf col pk pr),
    closedRange Z ho c.supplier.1 c.supplier.2.1 c.parent.2.1 op c.second legal
      col rang lower el eval⟩

section Realization
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable [Nonempty M] {P k φ F W : M}

theorem realizedRange (Z : modelsZF E) (col : InternalIteration.Collapse E P k φ F W) :
    ∃ S, Core.transSet E S ∧ ∀ x, E x S ↔ ∃ f a, Name E W f a x := by
  obtain ⟨S,hS⟩ := (existsRange E Z W).exists
  obtain ⟨p,d,_,_,dom,tab,tests⟩ := col
  have cover (x) : E x S ↔ ∃ f a, Name E W f a x := by
    rw [hS x]
    constructor
    · rintro ⟨z,h⟩
      obtain ⟨f,a,_,hz⟩ := (dom z).mp ((tab.1.1 z).mpr ⟨x,h⟩)
      exact ⟨f,a,z,hz,h⟩
    · rintro ⟨f,a,z,_,h⟩
      exact ⟨z,h⟩
  refine ⟨S,?_,cover⟩
  intro x hx y hy
  obtain ⟨f,a,h⟩ := (cover x).mp hx
  exact (cover y).mpr ((tests _ _ _ h).2 y hy)

private theorem sameName (Z : modelsZF E) (col : InternalIteration.Collapse E P k φ F W)
    {f a x y : M} (h : Name E W f a x) (g : Name E W f a y) : x = y := by
  obtain ⟨_,_,_,_,_,tab,_⟩ := col
  obtain ⟨z,hz,v⟩ := h
  obtain ⟨w,hw,u⟩ := g
  rw [(pairExists E Z f a).unique hw hz] at u
  exact unique tab v u

omit [Nonempty M] in
private theorem constantGraph (frag : Fragment E (fun x => E x P) P k)
    (x : M) (hx : E x P) :
    ∃ f, E f P ∧ graphOn E f k ∧ ∀ i, E i k → graphValue E f i x := by
  obtain ⟨tr,_,_,hk,ins,_⟩ := frag
  let a : {x // E x P} := ⟨k,hk⟩
  let _ : Nonempty {x // E x P} := ⟨a⟩
  let p : BinaryForm (Fin 1) := Core.eq none (some (some 0))
  let b : {x // E x P} := ⟨x,hx⟩
  obtain ⟨f,g,h⟩ := (ins 1 p ![b]).2 (fun _ _ => ⟨b,rfl⟩)
  refine ⟨f.val,f.property,(Absolute.graphIff (down tr) f a).mp g,?_⟩
  intro i hi
  let t : {x // E x P} := ⟨i,tr _ hk _ hi⟩
  obtain ⟨y,v,e⟩ := h t hi
  change y = b at e
  subst y
  exact (valueAbs tr f t b).mp v

private theorem sameGraph (Z : modelsZF E) {f g : M} (hf : graphOn E f k)
    (hg : graphOn E g k) (agree : ∀ i, E i k → ∃ y, graphValue E f i y ∧ graphValue E g i y) :
    f = g := by
  apply graphExt Z hf hg
  intro i x
  constructor
  · intro h
    obtain ⟨y,v,w⟩ := agree i ((hf.1.1 i).mpr ⟨x,h⟩)
    exact unique hf v h ▸ w
  · intro h
    obtain ⟨y,v,w⟩ := agree i ((hg.1.1 i).mpr ⟨x,h⟩)
    exact unique hg w h ▸ v

/-- Build the entire graph of the constant-name map inside V. -/
theorem realizedConstants (Z : SetTheory.models E Core.ZFC)
    (frag : Fragment E (fun x => E x P) P k) (lt : E k φ)
    (col : InternalIteration.Collapse E P k φ F W)
    {S : M} (cover : ∀ x, E x S ↔ ∃ f a, Name E W f a x) :
    ∃ L, Into E L P S ∧ ∀ x y, graphValue E L x y ↔ E x P ∧
      ∃ f, Name E W f k y ∧ ∀ i, E i k → graphValue E f i x := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  obtain ⟨total,valid⟩ := nameFacts zf col
  let R := fun x y => ∃ f, Name E W f k y ∧ ∀ i, E i k → graphValue E f i x
  have dr : Def₂ E R := by
    intro α x y
    unfold R Name
    have kp {β : Type} (i j : β) : D E (fun s => kuratowski E (s i) k (s j)) :=
      (pairD E (0 : Fin 3) 1 2).sub ![.inl i,.inr k,.inl j]
    repeat' first | apply kp | apply graphC | apply graphD | apply memC | apply D.imp
                  | apply D.all | apply D.ex | apply D.and
  obtain ⟨L,g,sel⟩ := D01_09b1.Internal.selectGraph Z P R dr (by
    intro x hx
    obtain ⟨f,hf,tab,c⟩ := constantGraph frag x hx
    obtain ⟨y,ny⟩ := total f k ⟨hf,tab,lt⟩
    exact ⟨y,f,ny,c⟩)
  have spec (x y) : graphValue E L x y ↔ E x P ∧ R x y := by
    constructor
    · intro h
      have hx := (g.1.1 x).mpr ⟨y,h⟩
      obtain ⟨z,v,r⟩ := sel x hx
      exact ⟨hx,unique g v h ▸ r⟩
    · rintro ⟨hx,f,hf,c⟩
      obtain ⟨z,v,b,hb,d⟩ := sel x hx
      have eq := sameGraph zf (valid _ _ _ hb).2.1 (valid _ _ _ hf).2.1
        (fun i hi => ⟨x,d i hi,c i hi⟩)
      subst b
      exact sameName zf col hb hf ▸ v
  refine ⟨L,⟨g,?_⟩,spec⟩
  intro x y h
  obtain ⟨_,f,u,_⟩ := (spec x y).mp h
  exact (cover y).mpr ⟨f,k,u⟩
end Realization

section NameMap
variable {A B k r g β d Q C U J N P s π l φ F W S L K : M}

/-- The relation before proving independence of representatives. -/
def ImageName (E : M → M → Prop) (C W π s x y : M) :=
  ∃ f a h b, Name E C f a x ∧ graphValue E π f h ∧ graphValue E s a b ∧ Name E W h b y

theorem selectNameMap [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (step : StepData E I k r g β A B d Q C U J)
    (c : Compared E I A B k r g N P s π l φ F)
    (inst : ∀ X Y f, Embedding E I X Y f → Instances E X Y f)
    (col : InternalIteration.Collapse E P l φ F W)
    (cover : ∀ x, E x S ↔ ∃ f a, Name E W f a x) :
    ∃ K, Into E K U S ∧ (∀ x y, graphValue E K x y → ImageName E C W π s x y) ∧
      ((∀ x y z, ImageName E C W π s x y → ImageName E C W π s x z → y = z) →
        ∀ f a x h b, Name E C f a x → graphValue E π f h → graphValue E s a b →
          ∃ y, Name E W h b y ∧ graphValue E K x y) := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  have par := c.parent.2.2.1
  have sup := c.supplier.2.2.1
  have lift (f a x h b) (nx : Name E C f a x) (v : graphValue E π f h)
      (w : graphValue E s a b) : ∃ y, Name E W h b y := by
    obtain ⟨_,tab,ar⟩ := (nameFacts zf step.quotient).2 _ _ _ nx
    exact (nameFacts zf col).1 h b ⟨par.1.2 _ _ v,
      (moveGraph step.parent.1 c.parent.1 par (inst _ _ _ par) c.critical.2 v tab).1,
      (moveMembership sup (inst _ _ _ sup) w c.support).mp ar⟩
  have defn : Def₂ E (ImageName E C W π s) := by
    intro α i j
    unfold ImageName Name
    repeat' first | apply graphC | apply pairD | apply D.and | apply D.ex
  obtain ⟨K,tab,sel⟩ := D01_09b1.Internal.selectGraph Z U _ defn (by
    intro x hx
    obtain ⟨f,a,nx⟩ := (step.range.2 x).mp hx
    obtain ⟨fb,_,ar⟩ := (nameFacts zf step.quotient).2 _ _ _ nx
    obtain ⟨h,v⟩ := (par.1.1.1.1 f).mp fb
    obtain ⟨b,w⟩ := (sup.1.1.1.1 a).mp (step.supplier.1 _ step.margin.2.1 _ ar)
    obtain ⟨y,ny⟩ := lift f a x h b nx v w
    exact ⟨y,f,a,h,b,nx,v,w,ny⟩)
  have sound (x y) (h : graphValue E K x y) : ImageName E C W π s x y := by
    obtain ⟨z,v,hz⟩ := sel x ((tab.1.1 x).mpr ⟨y,h⟩)
    exact unique tab v h ▸ hz
  refine ⟨K,⟨tab,?_⟩,sound,?_⟩
  · intro x y h
    obtain ⟨_,_,f,a,_,_,_,n⟩ := sound x y h
    exact (cover y).mpr ⟨f,a,n⟩
  · intro consistent f a x h b nx v w
    obtain ⟨y,ny⟩ := lift f a x h b nx v w
    obtain ⟨z,vz,hz⟩ := sel x ((step.range.2 x).mpr ⟨f,a,nx⟩)
    exact ⟨y,ny,consistent x z y hz ⟨f,a,h,b,nx,v,w,ny⟩ ▸ vz⟩

/-- For seeds strictly below the support, the identity function maps
to the identity function on the target critical point. -/
theorem copySeeds [Nonempty M] (Z : modelsZF E)
    (step : StepData E I k r g β A B d Q C U J)
    (c : Compared E I A B k r g N P s π l φ F)
    (inst : ∀ X Y f, Embedding E I X Y f → Instances E X Y f)
    (col : InternalIteration.Collapse E P l φ F W)
    (tr : Core.transSet E S) (lower : Embedding E I P S L)
    (eval : ∀ f a v, Rep E P l φ f a → graphValue E L f v →
      ∀ x, Name E W f a x ↔ graphValue E v a x)
    (names : ∀ f a x h b, Name E C f a x → graphValue E π f h → graphValue E s a b →
      ∃ y, Name E W h b y ∧ graphValue E K x y) :
    ∀ a b, E a r → graphValue E s a b → graphValue E K a b := by
  obtain ⟨f,hf,tab,id,seed⟩ := step.seeds
  obtain ⟨_,t,_,gt,it,st⟩ := seedBounds Z c.second tr lower (inst _ _ _ lower) col eval
  have par := c.parent.2.2.1
  obtain ⟨h,v⟩ := (par.1.1.1.1 f).mp hf
  obtain ⟨gh,ih⟩ := moveGraph step.parent.1 c.parent.1 par (inst _ _ _ par) c.critical.2 v tab
  have eq := sameGraph Z gh gt (fun i hi => ⟨i,ih id i hi,it i hi⟩)
  subst h
  intro a b ha w
  have sup := c.supplier.2.2.1
  have hb := (moveMembership sup (inst _ _ _ sup) w c.support).mp ha
  obtain ⟨y,ny,vy⟩ := names _ _ _ _ _ (seed a ha) v w
  exact sameName Z col ny (st b hb) ▸ vy
end NameMap

section CountableSets
variable {S k δ R a f : M}

/-- Collection on k bounds the range of a sequence. Separation removes
the unused witnesses even in a fragment without a Union axiom. -/
theorem rangeInFragment [Nonempty M] (Z : modelsZF E)
    (frag : Fragment E (fun x => E x S) S k)
    (os : E o S) (ok : setIncl E o k) (fs : E f S)
    (tab : graphOn E f o) (ran : isRange E f a) : E a S := by
  obtain ⟨tr,_,_,ks,ins,sep⟩ := frag
  let X := {x // E x S}
  let _ : Nonempty X := ⟨⟨k,ks⟩⟩
  let r := RelN E S
  let u : X := ⟨o,os⟩
  let g : X := ⟨f,fs⟩
  let T := fun i y => r i u → graphValue r g i y
  have dt : Def₂ r T := by
    intro α i y
    exact (memC r i u).imp (graphC r g i y)
  obtain ⟨n,p,v,e⟩ := Reflection.D.binary (R := T) (dt true false)
  obtain ⟨b,bound⟩ := (ins n p v).1 (by
    intro i _
    by_cases hi : r i u
    · obtain ⟨y,hy⟩ := (tab.1.1 i.val).mp hi
      exact ⟨⟨y,(inside tr fs hy).2⟩,(e _ _).mpr (fun _ => (valueAbs tr _ _ _).mpr hy)⟩
    · exact ⟨u,(e _ _).mpr (fun h => (hi h).elim)⟩)
  let pred := fun y : X => ∃ i, graphValue r g i y
  have dp : D r (fun s : Unit → X => pred (s ())) := by
    unfold pred
    apply D.ex
    apply graphC
  obtain ⟨m,q,w,eq⟩ := one (P := pred) dp
  obtain ⟨c,hc⟩ := (separationSemantics r q).mp (sep m q) b w
  have same : a = c.val := by
    apply (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl)))
    intro y
    rw [ran y]
    constructor
    · rintro ⟨i,hi⟩
      have io := (tab.1.1 i).mpr ⟨_,hi⟩
      let j : X := ⟨i,tr _ os _ io⟩
      obtain ⟨z,hz,t⟩ := bound j (ok _ io)
      have vz := (e j z).mp t io
      have hzc := (hc z).mpr ⟨hz,(eq z).mpr ⟨j,vz⟩⟩
      exact unique tab ((valueAbs tr g j z).mp vz) hi ▸ (show E z.val c.val from hzc)
    · intro hy
      let z : X := ⟨y,tr _ c.property _ hy⟩
      obtain ⟨i,vz⟩ := (eq z).mp ((hc z).mp hy).2
      exact ⟨i.val,(valueAbs tr _ _ _).mp vz⟩
  exact same.symm ▸ c.property

/-- A countable list from a regular level has a common level bound.
The list of indices need only be selected in V, since S is closed. -/
theorem rangeInLevel [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (frag : Fragment E (fun x => E x S) S k) (ok : setIncl E o k)
    (cl : Closed E o S) (reg : Regular E (fun x => E x S) o δ)
    (lev : Level E (fun x => E x S) δ R)
    (seq : Into E f o R) (ran : isRange E f a) : E a R := by
  have tr := frag.1
  have os := tr _ reg.1 _ reg.2.2.1
  have fs := cl f ⟨seq.1,fun i y v => tr _ lev.2.1 _ (seq.2 i y v)⟩
  have ha := rangeInFragment (E := E) (fun p h => Z _ (.inr h)) frag os ok fs seq.1 ran
  obtain ⟨_,_,ord,d,H,_,_,next,tab,top,rule⟩ := lev
  let T := fun i j => E j δ ∧ ∃ y W, graphValue E f i y ∧ graphValue E H j W ∧ setIncl E y W
  have dt : Def₂ E T := by
    intro α i j
    unfold T setIncl
    repeat' first | apply graphC | apply D.mem | apply memC | apply D.ex | apply D.all
                  | apply D.and | apply D.imp
  obtain ⟨g,gg,sel⟩ := D01_09b1.Internal.selectGraph Z o T dt (by
    intro i hi
    obtain ⟨y,v⟩ := (seq.1.1.1 i).mp hi
    obtain ⟨_,j,W,hj,w,sub⟩ := (rule _ _ top y).mp (seq.2 i y v)
    exact ⟨j,hj,y,W,v,w,sub⟩)
  have gd : Into E g o δ := by
    refine ⟨gg,?_⟩
    intro i j v
    obtain ⟨l,w,hl,_⟩ := sel i ((gg.1.1 i).mpr ⟨j,v⟩)
    exact unique gg w v ▸ hl
  have gs := cl g ⟨gg,fun i y v => tr _ reg.1 _ (gd.2 _ _ v)⟩
  obtain ⟨b,hb,gb⟩ := reg.2.2.2.2 o g reg.2.2.1 gs gd
  obtain ⟨B,vb⟩ := (tab.1.1 b).mp ((next b).mpr (.inl hb))
  refine (rule _ _ top a).mpr ⟨ha,b,B,hb,vb,?_⟩
  intro y hy
  obtain ⟨i,v⟩ := (ran y).mp hy
  obtain ⟨j,w,_,z,W,vz,vw,sub⟩ := sel i ((seq.1.1.1 i).mpr ⟨_,v⟩)
  obtain rfl := unique seq.1 vz v
  exact (rule _ _ vb _).mpr ⟨tr _ ha _ hy,j,W,gb.2 i j w,vw,sub⟩
end CountableSets

section Hereditary
variable [Nonempty M] {R Q a S k δ : M}

def RangeClosed (E : M → M → Prop) (o R : M) :=
  ∀ f a, Into E f o R → isRange E f a → E a R

private theorem enumerateSubset (Z : SetTheory.models E Core.ZFC)
    (inj : injectsInto E Q o) (sub : setIncl E a Q) (ne : ∃ x, E x a) :
    ∃ f, Into E f o a ∧ isRange E f a := by
  obtain ⟨g,gg,go,one⟩ := inj
  let T := fun i y => E y a ∧ ∀ x, E x a → graphValue E g x i → x = y
  have dt : Def₂ E T := by
    intro α i y
    unfold T
    repeat' first | apply graphC | apply memC | apply ExtenderTruth.Ambient.eqD
                  | apply D.and | apply D.all | apply D.imp
  obtain ⟨f,tab,sel⟩ := D01_09b1.Internal.selectGraph Z o T dt (by
    intro i _
    by_cases h : ∃ x, E x a ∧ graphValue E g x i
    · obtain ⟨x,hx,v⟩ := h
      exact ⟨x,hx,fun y _ w => one _ _ _ w v⟩
    · obtain ⟨x,hx⟩ := ne
      exact ⟨x,hx,fun y hy w => (h ⟨y,hy,w⟩).elim⟩)
  have into : Into E f o a := by
    refine ⟨tab,?_⟩
    intro i y v
    obtain ⟨z,w,hz,_⟩ := sel i ((tab.1.1 i).mpr ⟨_,v⟩)
    exact unique tab w v ▸ hz
  refine ⟨f,into,fun y => ⟨?_,fun ⟨i,v⟩ => into.2 i y v⟩⟩
  intro hy
  obtain ⟨i,v⟩ := (gg.1.1 y).mp (sub y hy)
  obtain ⟨z,w,_,u⟩ := sel i (go _ _ v)
  exact ⟨i,(u y hy v).symm ▸ w⟩

theorem countableTransitive (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (cl : RangeClosed E o R) (nat : setIncl E o R)
    (tr : Core.transSet E Q) (inj : injectsInto E Q o) : setIncl E Q R := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  intro x hx
  by_contra fail
  obtain ⟨y,hy,miss,least⟩ := minimal zf Q (fun z => ¬ E z R)
    (memC E () R).neg ⟨x,hx,fail⟩
  apply miss
  by_cases ne : ∃ z, E z y
  · obtain ⟨f,seq,ran⟩ := enumerateSubset Z inj (tr y hy) ne
    refine cl f y ⟨seq.1,?_⟩ ran
    intro i z v
    have hz := seq.2 i z v
    exact Classical.byContradiction (least z hz (tr _ hy _ hz))
  · obtain ⟨z,hz,empty⟩ := ho.1.1
    have eq := (extensionalitySemantics E).mp (zf _ ((memZF _).mpr (.inl rfl))) y z
      (fun a => iff_of_false (fun h => ne ⟨a,h⟩) (empty a))
    exact eq.symm ▸ nat z hz

private theorem twoIn (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (cl : RangeClosed E o R) {x y z : M} (hx : E x R) (hy : E y R)
    (pair : twoSet E x y z) : E z R := by
  obtain ⟨a,ha,empty⟩ := ho.1.1
  obtain ⟨b,hb,next⟩ := ho.1.2 a ha
  have ne : b ≠ a := by
    intro e
    have ab := (next a).mpr (.inr rfl)
    exact empty a (e ▸ ab)
  let T := fun i t => (i = a → t = x) ∧ (i ≠ a → t = y)
  have dt : Def₂ E T := by
    intro α i t
    have eq (j : α) (w : M) : D E (fun s => s j = w) :=
      (ExtenderTruth.Ambient.eqD E true false).sub (fun b => if b then .inl j else .inr w)
    exact ((eq i a).imp (eq t x)).and ((eq i a).neg.imp (eq t y))
  obtain ⟨f,tab,sel⟩ := D01_09b1.Internal.selectGraph Z o T dt (by
    intro i _
    by_cases h : i = a
    · exact ⟨x,fun _ => rfl,fun w => (w h).elim⟩
    · exact ⟨y,fun w => (h w).elim,fun _ => rfl⟩)
  have values (i t) (v : graphValue E f i t) : t = x ∨ t = y := by
    obtain ⟨u,w,p,q⟩ := sel i ((tab.1.1 i).mpr ⟨_,v⟩)
    rw [unique tab v w]
    exact (Classical.em (i = a)).imp p q
  refine cl f z ⟨tab,fun i t v => (values i t v).elim
    (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩ ?_
  intro t
  rw [pair t]
  constructor
  · rintro (rfl|rfl)
    · obtain ⟨u,v,p,_⟩ := sel a ha
      exact ⟨a,p rfl ▸ v⟩
    · obtain ⟨u,v,_,q⟩ := sel b hb
      exact ⟨b,q ne ▸ v⟩
  · exact fun ⟨i,v⟩ => values i t v

private theorem pairIn (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (cl : RangeClosed E o R) {x y z : M} (hx : E x R) (hy : E y R)
    (pair : kuratowski E x y z) : E z R := by
  obtain ⟨u,p,v,q,h⟩ := pair
  exact twoIn Z ho cl (twoIn Z ho cl hx hx p) (twoIn Z ho cl hx hy q) h
end Hereditary

section GraphCounts
variable [Nonempty M] {R Q f S k δ : M}

private theorem listPairs (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (cl : RangeClosed E o R) (sub : setIncl E Q R) (map : Into E f Q R)
    {g : M} (seq : Into E g o Q) (ran : isRange E g Q) :
    ∃ h, Into E h o R ∧ isRange E h f := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  let T := fun i z => ∃ x y, graphValue E g i x ∧ graphValue E f x y ∧ kuratowski E x y z
  have dt : Def₂ E T := by
    intro α i z
    unfold T
    repeat' first | apply graphC | apply pairD | apply D.ex | apply D.and
  obtain ⟨h,tab,sel⟩ := D01_09b1.Internal.selectGraph Z o T dt (by
    intro i hi
    obtain ⟨x,v⟩ := (seq.1.1.1 i).mp hi
    obtain ⟨y,w⟩ := (map.1.1.1 x).mp (seq.2 i x v)
    obtain ⟨z,p⟩ := (pairExists E zf x y).exists
    exact ⟨z,x,y,v,w,p⟩)
  refine ⟨h,⟨tab,?_⟩,?_⟩
  · intro i z v
    obtain ⟨u,w,x,y,px,py,p⟩ := sel i ((tab.1.1 i).mpr ⟨_,v⟩)
    rw [unique tab v w]
    exact pairIn Z ho cl (sub _ (seq.2 _ _ px)) (map.2 _ _ py) p
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,y,p⟩ := map.1.2 z hz
    obtain ⟨i,v⟩ := (ran x).mp hx
    obtain ⟨u,w,b,c,pb,pc,q⟩ := sel i ((seq.1.1.1 i).mpr ⟨_,v⟩)
    obtain rfl := unique seq.1 pb v
    obtain rfl := unique map.1 pc (show graphValue E f _ y from ⟨z,hz,p⟩)
    exact ⟨i,(pairExists E zf _ _).unique q p ▸ w⟩
  · rintro ⟨i,v⟩
    obtain ⟨u,w,x,y,_,⟨b,hb,p⟩,q⟩ := sel i ((tab.1.1 i).mpr ⟨_,v⟩)
    rw [unique tab v w]
    exact (pairExists E zf x y).unique p q ▸ hb

theorem closedOfRanges (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (cl : RangeClosed E o R) (nat : setIncl E o R) : Closed E o R := by
  have de : Def₂ E (fun i y => i = y) := by
    intro α i y
    exact ExtenderTruth.Ambient.eqD E i y
  obtain ⟨g,gg,sel⟩ := D01_09b1.Internal.selectGraph Z o _ de (fun i _ => ⟨i,rfl⟩)
  have seq : Into E g o o := by
    refine ⟨gg,?_⟩
    intro i y v
    have hi := (gg.1.1 i).mpr ⟨_,v⟩
    obtain ⟨z,w,rfl⟩ := sel i hi
    exact unique gg w v ▸ hi
  have ran : isRange E g o := by
    intro x
    refine ⟨?_,fun ⟨i,v⟩ => seq.2 i x v⟩
    intro hx
    obtain ⟨z,w,rfl⟩ := sel x hx
    exact ⟨_,w⟩
  intro f map
  obtain ⟨h,hs,hr⟩ := listPairs Z ho cl nat map seq ran
  exact cl h f hs hr

theorem countedOfRanges (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (cl : RangeClosed E o R) (nat : setIncl E o R)
    (tr : Core.transSet E Q) (inj : injectsInto E Q o) (ne : ∃ x, E x Q)
    (map : Into E f Q R) : Counted E o R f := by
  obtain ⟨g,seq,ran⟩ := enumerateSubset Z inj (a := Q) (fun _ => id) ne
  obtain ⟨h,hs,hr⟩ := listPairs Z ho cl (countableTransitive Z ho cl nat tr inj) map seq ran
  exact ⟨cl h f hs hr,h,closedOfRanges Z ho cl nat h hs,
    ⟨hs.1,fun i y v => (hr y).mpr ⟨i,v⟩⟩,fun y hy => (hr y).mp hy⟩

/-- Once the restricted embedding has been proved elementary, its
target and countability clauses follow without assuming that Q or
the restricted graph was given in the ultrapower. -/
theorem targetOfRegularLevel (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (frag : Fragment E (fun x => E x S) S k) (ok : setIncl E o k)
    (cl : Closed E o S) (reg : Regular E (fun x => E x S) o δ)
    (lev : Level E (fun x => E x S) δ R)
    (tr : Core.transSet E Q) (inj : injectsInto E Q o) (ne : ∃ x, E x Q)
    (em : Embedding E I Q R f) : Target E I Q R f := by
  have rc : RangeClosed E o R := fun _ _ => rangeInLevel Z frag ok cl reg lev
  have nat : setIncl E o R := by
    intro i hi
    have os := frag.1 _ reg.1 _ reg.2.2.1
    have ord := omegaOrder E (fun p h => Z _ (.inr h)) o ho
    exact subsetsInLevel Z frag.1 lev o reg.2.2.1 i (frag.1 _ os _ hi) (ord.1 i hi)
  refine ⟨?_,closedOfRanges Z ho rc nat,?_⟩
  · obtain ⟨_,_,ord,_,_,_,_,_,_,top,rule⟩ := lev
    intro x hx y hy
    obtain ⟨_,i,W,hi,w,sub⟩ := (rule _ _ top x).mp hx
    obtain ⟨ys,j,V,hj,v,inc⟩ := (rule _ _ w y).mp (sub _ hy)
    exact (rule _ _ top y).mpr ⟨ys,j,V,ord.1 _ hi _ hj,v,inc⟩
  · exact ⟨em,countedOfRanges Z ho rc nat tr inj ne em.1⟩
end GraphCounts

/-- Obtain the restriction in the ambient universe. This does not
require that the full copy map belong to the target. -/
theorem restrictCopy [Nonempty M] (Z : modelsZF E) (Q K : M) :
    ∃ u, Core.isRestriction E K Q u ∧
      ∀ x y, graphValue E u x y ↔ E x Q ∧ graphValue E K x y := by
  obtain ⟨u,rest⟩ := (existsRestriction E Z K Q).exists
  refine ⟨u,rest,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,p⟩
    obtain ⟨h,i,hi,t,q⟩ := (rest z).mp hz
    exact ⟨(ChangeBase.pairUnique q p).1 ▸ hi,z,h,p⟩
  · rintro ⟨hx,z,hz,p⟩
    exact ⟨z,(rest z).mpr ⟨hz,x,hx,y,p⟩,p⟩

theorem successorTarget [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o)
    {t D i j d Q G X M' k r g β A B C U J P l φ F W S L δ R u : M}
    (data : Data E I t D) (hi : E i o) (hj : Next E i j) (rq : Row E D j d Q G X M')
    (step : StepData E I k r g β A B d Q C U J)
    (parent : Fragment E (fun x => E x P) P l)
    (ord : isOrdSet E φ) (lt : E o φ)
    (col : InternalIteration.Collapse E P l φ F W)
    (ts : Core.transSet E S) (cl : Closed E o S)
    (lower : Embedding E I P S L) (el : Instances E P S L)
    (eval : ∀ f a v, Rep E P l φ f a → graphValue E L f v →
      ∀ x, Name E W f a x ↔ graphValue E v a x)
    (reg : Regular E (fun x => E x S) o δ) (lev : Level E (fun x => E x S) δ R)
    (em : Embedding E I Q R u) : Target E I Q R u := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  obtain ⟨⟨m,v,sub⟩,_⟩ := seedBounds zf parent ts lower el col eval
  have frag := embeddingFragment ts lower.1 el v parent
  obtain ⟨n,hn,next⟩ := ho.1.2 i hi
  have eq := (extensionalitySemantics E).mp (zf _ ((memZF _).mpr (.inl rfl))) n j
    (fun x => (next x).trans (hj x).symm)
  have jo : E j o := eq ▸ hn
  obtain ⟨_,_,_,_,_,T,_,_,_,_,_,⟨a,b,c,e,w,p,q,_⟩,tr,inj⟩ := data.rows j jo
  obtain ⟨a',b',c',e',w',p',q',_⟩ := rq
  obtain rfl := unique data.graph w w'
  obtain rfl := (ChangeBase.pairUnique p p').2
  obtain rfl := (ChangeBase.pairUnique q q').1
  have ru := step.range.1 _ step.cut.1 _ step.cut.2.1
  have rq' := subsetsInLevel Z step.range.1 step.cut.2.2.2 r step.cut.2.1 r ru (fun _ => id)
  exact targetOfRegularLevel Z ho frag (fun x hx => sub x (ord.1 _ lt x hx)) cl reg lev
    tr inj ⟨r,rq'⟩ em


section TestTransfer
variable {A B N P k r g s π l φ F : M}

theorem parentCoding [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    {t D i b β C U J : M} (data : Data E I t D)
    (hi : E i o) (active : Active E t i b k r g) (row : Row E D b β B C U J)
    {p : M} (pk : Coding E p k) (kr : E k r) :
    ∃ q, E q B ∧ Coding E q k := by
  have hb := (parentLe data hi active).elim
    ((omegaOrder E Z o ho).1 i hi b) (fun h => h.symm ▸ hi)
  obtain ⟨a,m,u,e,act,ku⟩ : ∃ a m u e, Active E t b a m u e ∧ E k u := by
    rcases parentLe data hi active with lt | eq
    · obtain ⟨a,m,u,e,_,_,_,_,_,act,_⟩ := data.rows b hb
      exact ⟨a,m,u,e,act,data.jumps _ _ _ _ _ _ _ _ _ hi lt active act⟩
    · subst b
      exact ⟨i,k,r,g,active,kr⟩
  have ha := (parentLe data hb act).elim
    ((omegaOrder E Z o ho).1 b hb a) (fun h => h.symm ▸ hb)
  obtain ⟨j,hj,next⟩ := ho.1.2 b hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ra,_⟩ := data.rows a ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rj,_⟩ := data.rows j hj
  have step := data.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb next act row ra rj
  obtain ⟨q,hq,_,qu,_⟩ := step.legal.2.2.2.2.2.2.2
  exact ⟨q,hq,codingInitial Z pk qu (qu.1.1 k ku)⟩

private theorem moveCoding [Nonempty M] (Z : modelsZF E) (ta : Core.transSet E A)
    (tn : Core.transSet E N) (em : Embedding E I A N s) (el : Instances E A N s)
    {p q : M} (v : graphValue E s p q) (w : graphValue E s k l) (pk : Coding E p k) :
    Coding E q l := by
  let a : {x // E x A} := ⟨p,(em.1.1.1.1 _).mpr ⟨_,v⟩⟩
  let b : {x // E x A} := ⟨k,(em.1.1.1.1 _).mpr ⟨_,w⟩⟩
  let c : {x // E x N} := ⟨q,em.1.2 _ _ v⟩
  let d : {x // E x N} := ⟨l,em.1.2 _ _ w⟩
  let _ : Nonempty {x // E x A} := ⟨a⟩
  let _ : Nonempty {x // E x N} := ⟨c⟩
  obtain ⟨t,h⟩ := Uniform.coding.{u} (0 : Fin 2) 1
  have mv := el 2 t ![a,b] ![c,d] (by intro i; fin_cases i; exact v; exact w)
  exact (codingAbs Z tn c d).mp ((h _ (RelN E N) ![c,d]).mp
    (mv.mp ((h _ (RelN E A) ![a,b]).mpr ((codingAbs Z ta a b).mpr pk))))

private def atomicRel (E : M → M → Prop) (m : Bool) : M → M → Prop :=
  if m then E else Eq

private def testRel (E : M → M → Prop) (m : Bool) (f h i j : M) :=
  ∃ x y, graphValue E f i x ∧ graphValue E h j y ∧ atomicRel E m x y

private theorem testAbs (tr : Core.transSet E A) (m : Bool) (f h i j : {x // E x A}) :
    testRel (RelN E A) m f h i j ↔ testRel E m f.val h.val i.val j.val := by
  have rel (x y : {x // E x A}) : atomicRel (RelN E A) m x y ↔ atomicRel E m x.val y.val := by
    cases m
    · exact Subtype.ext_iff
    · exact Iff.rfl
  constructor
  · rintro ⟨x,y,hx,hy,r⟩
    exact ⟨_,_,(valueAbs tr _ _ _).mp hx,(valueAbs tr _ _ _).mp hy,(rel x y).mp r⟩
  · rintro ⟨x,y,hx,hy,r⟩
    exact ⟨⟨x,(inside tr f.property hx).2⟩,⟨y,(inside tr h.property hy).2⟩,
      (valueAbs tr _ _ _).mpr hx,(valueAbs tr _ _ _).mpr hy,(rel _ _).mpr r⟩

private theorem binaryFormula (m : Bool) : Uniform.Express.{u} (fun _ r (v : Fin 5 → _) =>
    Binary r (v 0) (v 1) (v 2) (testRel r m (v 3) (v 4))) := by
  cases m <;> simp only [Binary,testRel,atomicRel,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    repeat' first | apply Uniform.val | apply Uniform.pair | apply Uniform.eqn
                  | apply Uniform.mem | apply Uniform.imp | apply Uniform.all
                  | apply Uniform.equiv | apply Uniform.conj | apply Uniform.ex

private theorem moveBinary (tb : Core.transSet E B) (tp : Core.transSet E P)
    (em : Embedding E I B P π) (el : Instances E B P π)
    {p q X Y f h f' h' : M} (m : Bool)
    (vp : graphValue E π p q) (vk : graphValue E π k l) (vx : graphValue E π X Y)
    (vf : graphValue E π f f') (vh : graphValue E π h h')
    (bin : Binary E p k X (testRel E m f h)) :
    Binary E q l Y (testRel E m f' h') := by
  have dom := em.1.1.1.1
  have ran := em.1.2
  let v : Fin 5 → {x // E x B} := ![⟨p,(dom _).mpr ⟨_,vp⟩⟩,⟨k,(dom _).mpr ⟨_,vk⟩⟩,
    ⟨X,(dom _).mpr ⟨_,vx⟩⟩,⟨f,(dom _).mpr ⟨_,vf⟩⟩,⟨h,(dom _).mpr ⟨_,vh⟩⟩]
  let w : Fin 5 → {x // E x P} := ![⟨q,ran _ _ vp⟩,⟨l,ran _ _ vk⟩,
    ⟨Y,ran _ _ vx⟩,⟨f',ran _ _ vf⟩,⟨h',ran _ _ vh⟩]
  let _ : Nonempty {x // E x B} := ⟨v 0⟩
  let _ : Nonempty {x // E x P} := ⟨w 0⟩
  obtain ⟨t,hform⟩ := binaryFormula.{u} m
  have mv := el 5 t v w (by
    intro i
    fin_cases i
    · exact vp
    · exact vk
    · exact vx
    · exact vf
    · exact vh)
  have before := (binaryAbs tb (v 0) (v 1) (v 2) (testAbs tb m (v 3) (v 4))).mpr bin
  exact (binaryAbs tp (w 0) (w 1) (w 2) (testAbs tp m (w 3) (w 4))).mp
    ((hform _ (RelN E P) w).mp (mv.mp ((hform _ (RelN E B) v).mpr before)))
end TestTransfer


section AtomicTests
variable {A N B P k r g s π l φ F : M}

private def seedHit (E : M → M → Prop) (p g X a b : M) :=
  ∃ Y z, graphValue E g X Y ∧ Pair E p a b z ∧ E z Y

private theorem hitAbs (tr : Core.transSet E A) (p g X a b : {x // E x A}) :
    seedHit (RelN E A) p g X a b ↔ seedHit E p.val g.val X.val a.val b.val := by
  constructor
  · rintro ⟨Y,z,h,pair,m⟩
    exact ⟨_,_,(valueAbs tr _ _ _).mp h,(codeAbs tr _ _ _ _).mp pair,m⟩
  · rintro ⟨Y,z,h,pair,m⟩
    exact ⟨⟨Y,(inside tr g.property h).2⟩,⟨z,codeInside tr p.property pair⟩,
      (valueAbs tr _ _ _).mpr h,(codeAbs tr _ _ _ _).mpr pair,m⟩

private theorem moveHit (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    {p q X Y a b a' b' : M}
    (vp : graphValue E s p q) (vg : graphValue E s g F) (vx : graphValue E s X Y)
    (va : graphValue E s a a') (vb : graphValue E s b b') :
    seedHit E p g X a b ↔ seedHit E q F Y a' b' := by
  have dom := em.1.1.1.1
  have ran := em.1.2
  let v : Fin 5 → {x // E x A} := ![⟨p,(dom _).mpr ⟨_,vp⟩⟩,⟨g,(dom _).mpr ⟨_,vg⟩⟩,
    ⟨X,(dom _).mpr ⟨_,vx⟩⟩,⟨a,(dom _).mpr ⟨_,va⟩⟩,⟨b,(dom _).mpr ⟨_,vb⟩⟩]
  let w : Fin 5 → {x // E x N} := ![⟨q,ran _ _ vp⟩,⟨F,ran _ _ vg⟩,
    ⟨Y,ran _ _ vx⟩,⟨a',ran _ _ va⟩,⟨b',ran _ _ vb⟩]
  let _ : Nonempty {x // E x A} := ⟨v 0⟩
  let _ : Nonempty {x // E x N} := ⟨w 0⟩
  have form : Uniform.Express.{u} (fun _ e (u : Fin 5 → _) =>
      seedHit e (u 0) (u 1) (u 2) (u 3) (u 4)) := by
    unfold seedHit
    repeat' first | apply Uniform.val | apply Uniform.pair | apply Uniform.mem | apply Uniform.conj | apply Uniform.ex
  obtain ⟨t,h⟩ := form
  have mv := el 5 t v w (by
    intro i
    fin_cases i
    · exact vp
    · exact vg
    · exact vx
    · exact va
    · exact vb)
  exact (hitAbs ta (v 0) (v 1) (v 2) (v 3) (v 4)).symm.trans
    ((h _ (RelN E A) v).symm.trans (mv.trans ((h _ (RelN E N) w).trans
      (hitAbs tn (w 0) (w 1) (w 2) (w 3) (w 4)))))

private theorem moveSubset (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s)
    {X Y : M} (vx : graphValue E s X Y) (vk : graphValue E s k l)
    (sub : setIncl E X k) : setIncl E Y l := by
  let a : {x // E x A} := ⟨X,(em.1.1.1.1 _).mpr ⟨_,vx⟩⟩
  let b : {x // E x A} := ⟨k,(em.1.1.1.1 _).mpr ⟨_,vk⟩⟩
  let c : {x // E x N} := ⟨Y,em.1.2 _ _ vx⟩
  let d : {x // E x N} := ⟨l,em.1.2 _ _ vk⟩
  let _ : Nonempty {x // E x A} := ⟨a⟩
  let _ : Nonempty {x // E x N} := ⟨c⟩
  have form : Uniform.Express.{u} (fun _ e (u : Fin 2 → _) => setIncl e (u 0) (u 1)) := by
    unfold setIncl
    repeat' first | apply Uniform.all | apply Uniform.imp | apply Uniform.mem
  obtain ⟨t,h⟩ := form
  have mv := el 2 t ![a,b] ![c,d] (by intro i; fin_cases i; exact vx; exact vk)
  exact (subAbs tn c d).mp ((h _ (RelN E N) ![c,d]).mp
    (mv.mp ((h _ (RelN E A) ![a,b]).mpr ((subAbs ta a b).mpr sub))))

/-- Separate a binary test in the parent using only its own parameters. -/
private theorem makeTest (frag : Fragment E (fun x => E x B) B k)
    {p f h : M} (m : Bool) (pb : E p B) (pk : Coding E p k)
    (fb : E f B) (hb : E h B) :
    ∃ X, E X B ∧ setIncl E X k ∧ Binary E p k X (testRel E m f h) := by
  obtain ⟨tr,_,_,kb,_,sep⟩ := frag
  let T := {x // E x B}
  let a : T := ⟨k,kb⟩
  let _ : Nonempty T := ⟨a⟩
  let r := RelN E B
  let q : T := ⟨p,pb⟩
  let u : T := ⟨f,fb⟩
  let v : T := ⟨h,hb⟩
  let pred := fun z : T => ∃ i j, r i a ∧ r j a ∧ Pair r q i j z ∧ testRel r m u v i j
  have dp : D r (fun s : Unit → T => pred (s ())) := by
    have pair {α : Type} (i j z : α) : D r (fun s => Pair r q (s i) (s j) (s z)) :=
      joinD r q i j z
    have rel {α : Type} (x y : α) : D r (fun s => atomicRel r m (s x) (s y)) := by
      cases m
      · exact ExtenderTruth.Ambient.eqD r x y
      · exact D.mem r x y
    unfold pred testRel
    repeat' first | apply pair | apply rel | apply graphC | apply memC | apply D.and | apply D.ex
  obtain ⟨n,t,w,eq⟩ := one (P := pred) dp
  obtain ⟨X,hX⟩ := (separationSemantics r t).mp (sep n t) a w
  have spec (z : T) : E z.val X.val ↔ E z.val k ∧ pred z :=
    (hX z).trans (and_congr_right fun _ => eq z)
  refine ⟨X.val,X.property,fun z hz => ((spec ⟨z,tr _ X.property _ hz⟩).mp hz).1,?_⟩
  intro i j z hi hj hz
  let b : T := ⟨i,tr _ kb _ hi⟩
  let c : T := ⟨j,tr _ kb _ hj⟩
  let d : T := ⟨z,codeInside tr pb hz⟩
  constructor
  · intro zx
    obtain ⟨_,x,y,hx,hy,pair,test⟩ := (spec d).mp zx
    have ⟨ex,ey⟩ := (pk.2.2.2.2 _ _ _ _ _ _ hx hy hi hj
      ((codeAbs tr q x y d).mp pair) hz).1.mp rfl
    rw [← ex,← ey]
    exact (testAbs tr m u v x y).mp test
  · intro test
    exact (spec d).mpr ⟨pk.2.2.2.1 _ _ _ hi hj hz,b,c,hi,hj,
      (codeAbs tr q b c d).mpr hz,(testAbs tr m u v b c).mpr test⟩

private theorem atomWithTest [Nonempty M] (Z : modelsZF E)
    {p q f h a b X : M} (m : Bool) (pk : Coding E p k) (qk : Coding E q k)
    (dom : ∀ U V, graphValue E g U V → setIncl E U k)
    (sub : setIncl E X k) (bin : Binary E q k X (testRel E m f h)) :
    Atom E p k g (atomicRel E m) f a h b ↔ seedHit E p g X a b := by
  have test : Binary E p k X (testRel E m f h) := fun i j z hi hj hz =>
    bin i j z hi hj (codingAgreement Z pk qk _ _ _ hi hj hz)
  constructor
  · rintro ⟨U,V,z,gv,hz,mem,other⟩
    have eq : U = X := by
      apply (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl)))
      intro w
      by_cases hw : E w k
      · obtain ⟨i,j,hi,hj,v⟩ := pk.2.2.1 w hw
        exact (other i j w hi hj v).trans (test i j w hi hj v).symm
      · exact iff_of_false (fun t => hw (dom _ _ gv _ t)) (fun t => hw (sub _ t))
    exact ⟨V,z,eq ▸ gv,hz,mem⟩
  · rintro ⟨V,z,v,hz,mem⟩
    exact ⟨X,V,z,v,hz,mem,test⟩
end AtomicTests


private theorem extenderDomain {A B k r g : M}
    (legal : Legal E (fun x => E x A) (fun x => E x B) o k r g) :
    ∀ U V, graphValue E g U V → setIncl E U k := by
  obtain ⟨_,_,_,_,pres,_⟩ := legal.2.2.2.2.2.2.2
  obtain ⟨d,dom,tab⟩ := pres.1
  exact fun U V h => ((dom U).mp ((tab.1.1 U).mpr ⟨V,h⟩)).2

/-- Transfer the parent test and supplier seed separately. Both images
of the separated subset of k coincide by the history comparison. -/
theorem imageNameAtoms [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    {t D i b k r g γ B Y Z' O β A d Q C U J N P s π l φ F W : M}
    (data : Data E I t D) (hi : E i o) (act : Active E t i b k r g)
    (rb : Row E D b γ B Y Z' O)
    (step : StepData E I k r g β A B d Q C U J)
    (c : Compared E I A B k r g N P s π l φ F)
    (inst : ∀ X Y f, Embedding E I X Y f → Instances E X Y f)
    (legal : Legal E (fun x => E x N) (fun x => E x P) o l φ F)
    (col : InternalIteration.Collapse E P l φ F W) :
    ∀ x y z w, ImageName E C W π s x y → ImageName E C W π s z w →
      (x = z ↔ y = w) ∧ (E x z ↔ E y w) := by
  obtain ⟨p,pa,pk,pr,_⟩ := step.legal.2.2.2.2.2.2.2
  obtain ⟨q,qb,qk⟩ := parentCoding Z ho data hi act rb pk step.legal.2.2.2.2.1
  have sup := c.supplier.2.2.1
  have par := c.parent.2.2.1
  have es := inst _ _ _ sup
  have ep := inst _ _ _ par
  obtain ⟨p',vp⟩ := (sup.1.1.1.1 p).mp pa
  obtain ⟨q',vq⟩ := (par.1.1.1.1 q).mp qb
  have pl := moveCoding Z step.supplier.1 c.supplier.1 sup es vp c.critical.1 pk
  have ps := moveCoding Z step.supplier.1 c.supplier.1 sup es vp c.support pr
  have ql := moveCoding Z step.parent.1 c.parent.1 par ep vq c.critical.2 qk
  rintro x y z w ⟨f,a,f',a',nx,vf,va,ny⟩ ⟨h,u,h',u',nz,vh,vu,nw⟩
  have src := collapseTests Z step.quotient pk pr _ _ _ nx _ _ _ nz
  have dst := collapseTests Z col pl ps _ _ _ ny _ _ _ nw
  have transfer (m : Bool) :
      Atom E p k g (atomicRel E m) f a h u ↔ Atom E p' l F (atomicRel E m) f' a' h' u' := by
    obtain ⟨X,xb,sub,bin⟩ := makeTest step.parent m qb qk
      ((par.1.1.1.1 _).mpr ⟨_,vf⟩) ((par.1.1.1.1 _).mpr ⟨_,vh⟩)
    obtain ⟨T,vx⟩ := (par.1.1.1.1 X).mp xb
    have vs := (c.maps X xb sub T).mp vx
    have small := moveSubset step.parent.1 c.parent.1 par ep vx c.critical.2 sub
    have test := moveBinary step.parent.1 c.parent.1 par ep m vq c.critical.2 vx vf vh bin
    exact (atomWithTest Z m pk qk (extenderDomain step.legal) sub bin).trans
      ((moveHit step.supplier.1 c.supplier.1 sup es vp c.extender vs va vu).trans
        (atomWithTest Z m pl ql (extenderDomain legal) small test).symm)
  exact ⟨src.1.trans ((transfer false).trans dst.1.symm),
    src.2.trans ((transfer true).trans dst.2.symm)⟩

/-- The graph on all representatives is independent of all choices,
injective, and preserves and reflects membership. -/
theorem atomicCopy [Nonempty M] (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    {t D i b k r g γ B Y Z' O β A d Q C U J N P s π l φ F W S : M}
    (data : Data E I t D) (hi : E i o) (act : Active E t i b k r g)
    (rb : Row E D b γ B Y Z' O)
    (step : StepData E I k r g β A B d Q C U J)
    (c : Compared E I A B k r g N P s π l φ F)
    (inst : ∀ X Y f, Embedding E I X Y f → Instances E X Y f)
    (col : InternalIteration.Collapse E P l φ F W)
    (cover : ∀ x, E x S ↔ ∃ f a, Name E W f a x) :
    ∃ K, Into E K U S ∧ (∀ x y, graphValue E K x y ↔ ImageName E C W π s x y) ∧
      (∀ x y z w, graphValue E K x y → graphValue E K z w →
        (x = z ↔ y = w) ∧ (E x z ↔ E y w)) ∧
      ∀ f a x h b, Name E C f a x → graphValue E π f h → graphValue E s a b →
        ∃ y, Name E W h b y ∧ graphValue E K x y := by
  have zf : modelsZF E := fun p h => Z _ (.inr h)
  have legal := moveLegal Z ho step.supplier.1 (inst _ _ _ c.supplier.2.2.1) step.legal c
  have atoms := imageNameAtoms zf ho data hi act rb step c inst legal col
  obtain ⟨K,tab,sound,complete⟩ := selectNameMap Z step c inst col cover
  have names := complete (fun x y z hy hz => (atoms x y x z hy hz).1.mp rfl)
  refine ⟨K,tab,fun x y => ⟨sound x y,?_⟩,
    fun x y z w v u => atoms _ _ _ _ (sound _ _ v) (sound _ _ u),names⟩
  rintro ⟨f,a,h,b,nx,v,w,ny⟩
  obtain ⟨z,nz,vz⟩ := names f a x h b nx v w
  exact sameName zf col nz ny ▸ vz


section CutTransfer
variable {A N s d δ Q R : M}

private def BoundedMaps (E : M → M → Prop) (d : M) :=
  ∀ a f, E a d → Into E f a d → ∃ b, E b d ∧ Into E f a b

private theorem boundedAbs (tr : Core.transSet E A) (a : {x // E x A}) :
    BoundedMaps (RelN E A) a ↔
      ∀ d f, E d a.val → E f A → Into E f d a.val → ∃ b, E b a.val ∧ Into E f d b := by
  constructor
  · intro h d f hd hf hi
    let d' := (⟨d,tr _ a.property _ hd⟩ : {x // E x A})
    let f' := (⟨f,hf⟩ : {x // E x A})
    obtain ⟨b,hb,t⟩ := h d' f' hd ((Absolute.finiteIff (down tr) a d' f').mpr hi)
    exact ⟨b.val,hb,(Absolute.finiteIff (down tr) b d' f').mp t⟩
  · intro h d f hd hi
    obtain ⟨b,hb,t⟩ := h d.val f.val hd f.property ((Absolute.finiteIff (down tr) a d f).mp hi)
    let b' := (⟨b,tr _ a.property _ hb⟩ : {x // E x A})
    exact ⟨b',hb,(Absolute.finiteIff (down tr) b' d f).mpr t⟩

theorem moveRegular [Nonempty M] (Z : modelsZF E) (ho : Omega.leastInductive E o)
    (ta : Core.transSet E A) (tn : Core.transSet E N)
    (em : Embedding E I A N s) (el : Instances E A N s) (v : graphValue E s d δ)
    (reg : Regular E (fun x => E x A) o d) : Regular E (fun x => E x N) o δ := by
  obtain ⟨da,ord,od,⟨_,ini⟩,bd⟩ := reg
  have dn := em.1.2 _ _ v
  have fixed := fixesOmega Z ho ta tn (ta _ da _ od) em el
  let a : {x // E x A} := ⟨d,da⟩
  let b : {x // E x N} := ⟨δ,dn⟩
  let _ : Nonempty {x // E x A} := ⟨a⟩
  let _ : Nonempty {x // E x N} := ⟨b⟩
  have mv (p : TupleForm 1) := el 1 p (fun _ => a) (fun _ => b) (fun _ => v)
  have init : isInitial (RelN E N) b := by
    apply (sizeRealize (RelN E N) (fun _ : Fin 1 => b) 0 0).2.2.1.mp
    exact (mv (Core.initialOrdinal 0)).mp
      ((sizeRealize (RelN E A) (fun _ : Fin 1 => a) 0 0).2.2.1.mpr ini)
  refine ⟨dn,(ordinalAbs Z tn b).mp init.1,(moveMembership em el fixed v).mp od,
    ⟨dn,init⟩,(boundedAbs tn b).mp ?_⟩
  have form : Uniform.Express.{u} (fun _ r (v : Fin 1 → _) => BoundedMaps r (v 0)) := by
    unfold BoundedMaps
    repeat' first | apply Uniform.into | apply Uniform.mem | apply Uniform.all
                  | apply Uniform.imp | apply Uniform.conj | apply Uniform.ex
  obtain ⟨p,hp⟩ := form
  exact (hp _ (RelN E N) (fun _ => b)).mp
    ((mv p).mp ((hp _ (RelN E A) (fun _ => a)).mpr ((boundedAbs ta a).mpr bd)))

private def Hierarchy (E : M → M → Prop) (a T : M) :=
  isOrdSet E a ∧ ∃ d H, Next E a d ∧ graphOn E H d ∧ graphValue E H a T ∧
    ∀ i U, graphValue E H i U → ∀ x, E x U ↔
      ∃ j W, E j i ∧ graphValue E H j W ∧ setIncl E x W

private theorem hierarchyFormula : Uniform.Express.{u} (fun _ r (v : Fin 2 → _) =>
    Hierarchy r (v 0) (v 1)) := by
  unfold Hierarchy Next setIncl
  repeat' first | apply Uniform.ord | apply Uniform.fn | apply Uniform.val | apply Uniform.mem
                | apply Uniform.eqn | apply Uniform.equiv | apply Uniform.imp | apply Uniform.disj
                | apply Uniform.conj | apply Uniform.all | apply Uniform.ex

private theorem hierarchyAbs [Nonempty M] (Z : modelsZF E) (tr : Core.transSet E A)
    (a T : {x // E x A}) :
    Hierarchy (RelN E A) a T ↔ Level E (fun x => E x A) a.val T.val := by
  constructor
  · rintro ⟨ord,d,H,next,tab,top,rule⟩
    refine ⟨a.property,T.property,(ordinalAbs Z tr a).mp ord,d.val,H.val,d.property,H.property,
      Absolute.nextUp (down tr) (i := a) (j := d) next,
      (Absolute.graphIff (down tr) H d).mp tab,(valueAbs tr H a T).mp top,?_⟩
    intro i U v x
    obtain ⟨hi,hu⟩ := inside tr H.property v
    let b : {x // E x A} := ⟨i,hi⟩
    let B : {x // E x A} := ⟨U,hu⟩
    have step := rule b B ((valueAbs tr H b B).mpr v)
    constructor
    · intro hx
      let y : {x // E x A} := ⟨x,tr _ hu _ hx⟩
      obtain ⟨j,W,hj,w,sub⟩ := (step y).mp hx
      exact ⟨y.property,j.val,W.val,hj,(valueAbs tr _ _ _).mp w,(subAbs tr y W).mp sub⟩
    · rintro ⟨xa,j,W,hj,w,sub⟩
      obtain ⟨ja,wa⟩ := inside tr H.property w
      exact (step ⟨x,xa⟩).mpr ⟨⟨j,ja⟩,⟨W,wa⟩,hj,(valueAbs tr _ _ _).mpr w,
        (subAbs tr _ _).mpr sub⟩
  · rintro ⟨_,_,ord,d,H,da,ha,next,tab,top,rule⟩
    let b : {x // E x A} := ⟨d,da⟩
    let h : {x // E x A} := ⟨H,ha⟩
    refine ⟨(ordinalAbs Z tr a).mpr ord,b,h,nextDown next,
      (Absolute.graphIff (down tr) h b).mpr tab,(valueAbs tr h a T).mpr top,?_⟩
    intro i U v x
    have step := rule _ _ ((valueAbs tr h i U).mp v) x.val
    constructor
    · intro hx
      obtain ⟨_,j,W,hj,w,sub⟩ := step.mp hx
      obtain ⟨ja,wa⟩ := inside tr ha w
      exact ⟨⟨j,ja⟩,⟨W,wa⟩,hj,(valueAbs tr _ _ _).mpr w,(subAbs tr _ _).mpr sub⟩
    · rintro ⟨j,W,hj,w,sub⟩
      exact step.mpr ⟨x.property,j.val,W.val,hj,(valueAbs tr _ _ _).mp w,(subAbs tr _ _).mp sub⟩

theorem moveLevel [Nonempty M] (Z : modelsZF E) (ta : Core.transSet E A)
    (tn : Core.transSet E N) (em : Embedding E I A N s) (el : Instances E A N s)
    (v : graphValue E s d δ) (w : graphValue E s Q R)
    (lev : Level E (fun x => E x A) d Q) : Level E (fun x => E x N) δ R := by
  let a : {x // E x A} := ⟨d,lev.1⟩
  let b : {x // E x A} := ⟨Q,lev.2.1⟩
  let c : {x // E x N} := ⟨δ,em.1.2 _ _ v⟩
  let e : {x // E x N} := ⟨R,em.1.2 _ _ w⟩
  let _ : Nonempty {x // E x A} := ⟨a⟩
  let _ : Nonempty {x // E x N} := ⟨c⟩
  obtain ⟨t,h⟩ := hierarchyFormula.{u}
  have mv := el 2 t ![a,b] ![c,e] (by intro i; fin_cases i; exact v; exact w)
  exact (hierarchyAbs Z tn c e).mp ((h _ (RelN E N) ![c,e]).mp
    (mv.mp ((h _ (RelN E A) ![a,b]).mpr ((hierarchyAbs Z ta a b).mpr lev))))
end CutTransfer


section Segment
variable {S δ R k φ : M}

private theorem levelTrans (lev : Level E (fun x => E x S) δ R) : Core.transSet E R := by
  obtain ⟨_,_,ord,_,_,_,_,_,_,top,rule⟩ := lev
  intro x hx y hy
  obtain ⟨_,i,W,hi,w,sub⟩ := (rule _ _ top x).mp hx
  obtain ⟨ys,j,V,hj,v,inc⟩ := (rule _ _ w y).mp (sub _ hy)
  exact (rule _ _ top y).mpr ⟨ys,j,V,ord.1 _ hi _ hj,v,inc⟩

private theorem levelSubset (lev : Level E (fun x => E x S) δ R)
    (a x : M) (ha : E a R) (hs : E x S) (sub : setIncl E x a) : E x R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,top,rule⟩ := lev
  obtain ⟨_,i,W,hi,w,h⟩ := (rule _ _ top a).mp ha
  exact (rule _ _ top x).mpr ⟨hs,i,W,hi,w,fun z hz => h z (sub z hz)⟩

private theorem levelRelations (ts : Core.transSet E S)
    (lev : Level E (fun x => E x S) δ R) (lim : ∀ i, E i δ → ∃ j, E j δ ∧ E i j)
    (a b e : M) (ha : E a R) (hb : E b R) (hs : E e S) (rel : CopyCut.RelationOn E a b e) :
    E e R := by
  obtain ⟨_,_,ord,_,H,_,_,next,tab,top,rule⟩ := lev
  obtain ⟨_,i,U,hi,vu,au⟩ := (rule _ _ top a).mp ha
  obtain ⟨_,j,V,hj,vv,bv⟩ := (rule _ _ top b).mp hb
  have mono (x y X Y) (xy : E x y) (vx : graphValue E H x X) (vy : graphValue E H y Y) :
      setIncl E X Y := by
    intro z hz
    obtain ⟨zs,t,T,ht,vt,sub⟩ := (rule _ _ vx z).mp hz
    have yd := (tab.1.1 _).mpr ⟨_,vy⟩
    have oy : isOrdSet E y := ((next _).mp yd).elim (ordMember ord) (fun e => e.symm ▸ ord)
    exact (rule _ _ vy _).mpr ⟨zs,t,T,oy.1 _ xy _ ht,vt,sub⟩
  obtain ⟨m,W,hm,vw,aw,bw⟩ : ∃ m W, E m δ ∧ graphValue E H m W ∧
      setIncl E a W ∧ setIncl E b W := by
    rcases ord.2.2.2.1 _ hi _ hj with eq|lt|gt
    · subst j
      obtain rfl := unique tab vu vv
      exact ⟨_,_,hi,vu,au,bv⟩
    · exact ⟨_,_,hj,vv,fun x hx => mono _ _ _ _ lt vu vv x (au _ hx),bv⟩
    · exact ⟨_,_,hi,vu,au,fun x hx => mono _ _ _ _ gt vv vu x (bv _ hx)⟩
  obtain ⟨n,hn,mn⟩ := lim m hm
  obtain ⟨l,hl,nl⟩ := lim n hn
  obtain ⟨N,vn⟩ := (tab.1.1 n).mp ((next n).mpr (.inl hn))
  obtain ⟨L,vl⟩ := (tab.1.1 l).mp ((next l).mpr (.inl hl))
  refine (rule _ _ top e).mpr ⟨hs,l,L,hl,vl,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,u,hu,v,hv,p⟩ := rel z hz
  have zs := ts _ hs _ hz
  have un := (rule _ _ vn u).mpr ⟨ts _ zs _ ((p u).mpr (.inl rfl)),m,W,mn,vw,
    fun t ht => ((hu t).mp ht).elim (fun e => e.symm ▸ aw x hx) (fun e => e.symm ▸ aw x hx)⟩
  have vn' := (rule _ _ vn v).mpr ⟨ts _ zs _ ((p v).mpr (.inr rfl)),m,W,mn,vw,
    fun t ht => ((hv t).mp ht).elim (fun e => e.symm ▸ aw x hx) (fun e => e.symm ▸ bw y hy)⟩
  exact (rule _ _ vl z).mpr ⟨zs,n,N,nl,vn,fun t ht =>
    ((p t).mp ht).elim (fun e => e.symm ▸ un) (fun e => e.symm ▸ vn')⟩

/-- Bound a family of witnesses by a single member of the segment.
Select hierarchy indices in S so that regularity there applies. -/
private theorem boundFamily (frag : Fragment E (fun x => E x S) S k)
    (reg : Regular E (fun x => E x S) o δ) (lev : Level E (fun x => E x S) δ R)
    (lt : E φ δ) (sub : setIncl E φ k) {f : M} (fs : E f S) (seq : Into E f φ R) :
    ∃ B, E B R ∧ Into E f φ B := by
  have ts := frag.1
  have ps := ts _ reg.1 _ lt
  obtain ⟨ds,_,_,_,H,_,hs,next,tab,top,rule⟩ := lev
  let X := {x // E x S}
  let _ : Nonempty X := ⟨⟨φ,ps⟩⟩
  let r := RelN E S
  let d : X := ⟨δ,ds⟩
  let u : X := ⟨f,fs⟩
  let h : X := ⟨H,hs⟩
  let T := fun i j => r j d ∧ ∃ y W, graphValue r u i y ∧ graphValue r h j W ∧ setIncl r y W
  have dt : Def₂ r T := by
    intro α i j
    unfold T setIncl
    repeat' first | apply graphC | apply D.mem | apply memC | apply D.ex | apply D.all
                  | apply D.and | apply D.imp
  obtain ⟨g,gs,gg,sel⟩ := selectBelow frag ps sub (R := T) dt (by
    intro i hi
    obtain ⟨y,v⟩ := (seq.1.1.1 _).mp hi
    obtain ⟨ys,j,W,hj,w,inc⟩ := (rule _ _ top y).mp (seq.2 _ _ v)
    obtain ⟨js,ws⟩ := inside ts hs w
    exact ⟨⟨j,js⟩,hj,⟨y,ys⟩,⟨W,ws⟩,(valueAbs ts _ _ _).mpr v,
      (valueAbs ts _ _ _).mpr w,(subAbs ts _ _).mpr inc⟩)
  have gd : Into E g φ δ := by
    refine ⟨gg,?_⟩
    intro i j v
    have hi := (gg.1.1 i).mpr ⟨_,v⟩
    obtain ⟨l,w,hl,_⟩ := sel ⟨i,ts _ ps _ hi⟩ hi
    exact unique gg w v ▸ (show E l.val δ from hl)
  obtain ⟨b,hb,gb⟩ := reg.2.2.2.2 φ g lt gs gd
  obtain ⟨B,vb⟩ := (tab.1.1 b).mp ((next b).mpr (.inl hb))
  have br := (rule _ _ top B).mpr ⟨(inside ts hs vb).2,b,B,hb,vb,fun _ => id⟩
  refine ⟨B,br,seq.1,?_⟩
  intro i y v
  have hi := (seq.1.1.1 i).mpr ⟨_,v⟩
  obtain ⟨j,w,_,z,W,vz,vw,inc⟩ := sel ⟨i,ts _ ps _ hi⟩ hi
  rw [unique seq.1 v ((valueAbs ts u _ z).mp vz)]
  exact (rule _ _ vb _).mpr ⟨z.property,j.val,W.val,gb.2 i j.val w,
    (valueAbs ts h _ _).mp vw,(subAbs ts _ _).mp inc⟩

open FirstOrder.Language

/-- Interpret a formula of the level as a formula of the surrounding set model.
The new free slot holds the level itself. -/
private def atLevel {α : Type} (r : M → M → Prop) (a : M) (p : Form α) (v : α → M) :=
  Core.truth r (Core.translate (Core.mem none (some none)) some p) (fun i => i.elim a v)

private theorem levelTruth {α : Type} (ts : Core.transSet E S) (rs : E R S)
    (p : Form α) (v : α → {x // E x R}) (w : α → {x // E x S})
    (same : ∀ i, (w i).val = (v i).val) :
    Core.truth (RelN E R) p v ↔ atLevel (RelN E S) ⟨R,rs⟩ p w := by
  let X := {x // E x R}
  let Y := {x : {x // E x S} // E x.val R}
  let _ := Core.interpret (RelN E R)
  let _ := Core.interpret (fun x y : Y => E x.val.val y.val.val)
  let j : L.Equiv X Y :=
    { toFun := fun x => ⟨⟨x.val,ts R rs _ x.property⟩,x.property⟩
      invFun := fun x => ⟨x.val.val,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_fun' := fun f => nomatch f
      map_rel' := fun _ _ => Iff.rfl }
  have eq : w = Subtype.val ∘ (j ∘ v) := funext fun i => Subtype.ext (same i)
  rw [eq]
  exact (StrongHomClass.realize_formula j p (v := v)).symm.trans
    (setInterpretation (RelN E S) ⟨R,rs⟩ p (j ∘ v))

private theorem levelDef [Nonempty M] {α β : Type} [Finite α] (r : M → M → Prop)
    (a : M) (p : Form α) (v : (β → M) → α → M) (f : α → β ⊕ M)
    (h : ∀ s i, (f i).elim s id = v s i) :
    D r (fun s => atLevel r a p (v s)) := by
  refine ⟨Option α,inferInstance,Core.translate (Core.mem none (some none)) some p,
    fun i => i.elim (.inr a) f,fun s => ?_⟩
  unfold atLevel Core.truth JointFoundations.FND02.satisfies Core.satisfies
  apply iff_of_eq
  congr 1
  funext i
  cases i with
  | none => rfl
  | some i => exact h s i

/-- Separate in S using R as a parameter. The resulting subset is again in R. -/
private theorem levelSeparation (frag : Fragment E (fun x => E x S) S k)
    (lev : Level E (fun x => E x S) δ R) (hr : E φ R) :
    letI : Nonempty {x // E x R} := ⟨⟨φ,hr⟩⟩
    ∀ n (p : Form (Option (Fin n))), Core.satisfies (RelN E R) (Core.separation p) default := by
  obtain ⟨ts,_,_,ks,_,sep⟩ := frag
  let X := {x // E x S}
  let _ : Nonempty X := ⟨⟨k,ks⟩⟩
  let _ : Nonempty {x // E x R} := ⟨⟨φ,hr⟩⟩
  let r := RelN E S
  let a : X := ⟨R,lev.2.1⟩
  let up : {x // E x R} → X := fun x => ⟨x.val,ts _ a.property _ x.property⟩
  intro n p
  apply (separationSemantics (RelN E R) p).mpr
  intro d v
  let T := fun y : X => atLevel r a p (fun i => i.elim y (up ∘ v))
  have dt : D r (fun s : Unit → X => T (s ())) := by
    exact levelDef r a p (fun s i => i.elim (s ()) (up ∘ v))
      (fun i => i.elim (.inl ()) (Sum.inr ∘ up ∘ v)) (by rintro s (_|i) <;> rfl)
  obtain ⟨m,q,w,hq⟩ := one (P := T) dt
  obtain ⟨b,hb⟩ := (separationSemantics r q).mp (sep m q) (up d) w
  have sub : setIncl E b.val d.val :=
    fun x hx => ((hb ⟨x,ts _ b.property _ hx⟩).mp hx).1
  refine ⟨⟨b.val,levelSubset lev _ _ d.property b.property sub⟩,fun y => ?_⟩
  have tr := levelTruth ts a.property p (fun i => i.elim y v)
    (fun i => i.elim (up y) (up ∘ v)) (by rintro (_|i) <;> rfl)
  exact (hb (up y)).trans (and_congr_right' ((hq (up y)).trans tr.symm))

/-- Choose witnesses in the surrounding model for a formula relativized to R.
Bound their hierarchy indices by regularity, and use the bound both for
Collection and to place the whole choice graph in R. -/
private theorem levelInstances (frag : Fragment E (fun x => E x S) S k)
    (reg : Regular E (fun x => E x S) o δ) (lev : Level E (fun x => E x S) δ R)
    (lim : ∀ i, E i δ → ∃ j, E j δ ∧ E i j)
    (lt : E φ δ) (sub : setIncl E φ k) (pr : E φ R) :
    letI : Nonempty {x // E x R} := ⟨⟨φ,pr⟩⟩
    CopyCut.Instances (RelN E R) ⟨φ,pr⟩ := by
  have ts := frag.1
  have tr := levelTrans lev
  have ps := ts _ reg.1 _ lt
  let X := {x // E x S}
  let Y := {x // E x R}
  let _ : Nonempty X := ⟨⟨φ,ps⟩⟩
  let _ : Nonempty Y := ⟨⟨φ,pr⟩⟩
  let r := RelN E S
  let a : X := ⟨R,lev.2.1⟩
  let up : Y → X := fun x => ⟨x.val,ts _ a.property _ x.property⟩
  intro n p v
  let W := fun i y : Y => Core.truth (RelN E R) p (fun t => t.elim y (fun j => j.elim i v))
  let T := fun i y : X => r y a ∧
    atLevel r a p (fun t => t.elim y (fun j => j.elim i (up ∘ v)))
  have dt : Def₂ r T := by
    intro α i y
    refine (memC r y a).and ?_
    exact levelDef r a p (fun s t => t.elim (s y) (fun j => j.elim (s i) (up ∘ v)))
      (fun t => t.elim (.inl y) (fun j => j.elim (.inl i) (Sum.inr ∘ up ∘ v)))
      (by rintro s (_|_|j) <;> rfl)
  have agree (i y : Y) : W i y ↔ T (up i) (up y) := by
    have h := levelTruth ts a.property p (fun t => t.elim y (fun j => j.elim i v))
      (fun t => t.elim (up y) (fun j => j.elim (up i) (up ∘ v))) (by
        rintro (_|_|j) <;> rfl)
    exact ⟨fun w => ⟨y.property,h.mp w⟩,fun w => h.mpr w.2⟩
  have chooseAll (total : ∀ i : Y, E i.val φ → ∃ y, W i y) :
      ∃ B f : Y, graphOn (RelN E R) f ⟨φ,pr⟩ ∧
        ∀ i : Y, E i.val φ → ∃ y : Y, E y.val B.val ∧ graphValue (RelN E R) f i y ∧ W i y := by
    obtain ⟨f,fs,g,sel⟩ := selectBelow frag ps sub (R := T) dt (by
      intro i hi
      let z : Y := ⟨i.val,tr _ pr _ hi⟩
      obtain ⟨y,hy⟩ := total z hi
      exact ⟨up y,(agree z y).mp hy⟩)
    have point (i : Y) (hi : E i.val φ) : ∃ y : Y, graphValue E f i.val y.val ∧ W i y := by
      obtain ⟨y,w,hy⟩ := sel (up i) hi
      exact ⟨⟨y.val,hy.1⟩,w,(agree _ _).mpr hy⟩
    have seq : Into E f φ R := by
      refine ⟨g,?_⟩
      intro i y w
      have hi := (g.1.1 i).mpr ⟨y,w⟩
      obtain ⟨z,vz,_⟩ := point ⟨i,tr _ pr _ hi⟩ hi
      exact unique g vz w ▸ z.property
    obtain ⟨B,br,bd⟩ := boundFamily frag reg lev lt sub fs seq
    have fr : E f R := by
      apply levelRelations ts lev lim φ B f pr br fs
      intro z hz
      obtain ⟨i,hi,y,h⟩ := g.2 z hz
      exact ⟨i,hi,y,bd.2 i y ⟨z,hz,h⟩,h⟩
    refine ⟨⟨B,br⟩,⟨f,fr⟩,(Absolute.graphIff (down tr) _ _).mpr g,?_⟩
    intro i hi
    obtain ⟨y,w,hy⟩ := point i hi
    exact ⟨y,bd.2 _ _ w,(valueAbs tr _ _ _).mpr w,hy⟩
  constructor
  · intro total
    obtain ⟨B,_,_,w⟩ := chooseAll total
    refine ⟨B,fun i hi => ?_⟩
    obtain ⟨y,hy,_,h⟩ := w i hi
    exact ⟨y,hy,h⟩
  · intro total
    obtain ⟨_,f,g,w⟩ := chooseAll total
    refine ⟨f,g,fun i hi => ?_⟩
    obtain ⟨y,_,hy,h⟩ := w i hi
    exact ⟨y,hy,h⟩

/-- A regular cut inherits the required schemes on any smaller ordinal
contained in the domain of the surrounding choice instances. -/
theorem regularFragment [Nonempty M] (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (frag : Fragment E (fun x => E x S) S k)
    (cl : Closed E o S) (reg : Regular E (fun x => E x S) o δ)
    (lev : Level E (fun x => E x S) δ R) (lt : E φ δ) (sub : setIncl E φ k) :
    Fragment E (fun x => E x S) R φ := by
  have lim := boundedLimit Z ho frag.1 cl reg.1 reg.2.2.1 reg.2.2.2.2
  have pr := subsetsInLevel Z frag.1 lev φ lt φ (frag.1 _ reg.1 _ lt) (fun _ => id)
  exact ⟨levelTrans lev,levelSubset lev,levelRelations frag.1 lev lim,pr,
    levelInstances frag reg lev lim lt sub pr,levelSeparation frag lev pr⟩
end Segment

/-- Assemble the copied step from the five independent child statements.
In particular the selected graph, its elementarity and its countability
all concern the same restriction of the map on names. -/
theorem copy_conditional
    (quotient : InternalCopyQuotient.Expected.quotient.{u})
    (truth : InternalCopyTruth.Expected.truth.{u})
    (agreement : InternalCopyAgreement.Expected.agreement.{u})
    (inaccessible : InternalCopyInaccessible.Expected.inaccessible.{u})
    (restriction : InternalCopyRestriction.Expected.restrict.{u}) :
    Expected.copy.{u} := by
  intro V _ e z o ho tree rows nice diagram I p laws programs inst v H T q t D reduction
    i j P σ hi hj hist b k r g β A C U J γ B Y Z O d Q G X M N P' s π
    act ra rb rq hn hp hs hπ
  have zf : modelsZF e := fun a h => z a (.inr h)
  have data := reduction.diagram
  obtain ⟨step,l,φ,F,c,legal,op,shared,tests,consequences⟩ :=
    copyInputs z ho inst data hist hi hj act ra rb rq hn hp hs hπ
  have images : graphValue e s k l ∧ graphValue e π k l ∧
      graphValue e s r φ ∧ graphValue e s g F :=
    ⟨c.critical.1,c.critical.2,c.support,c.extender⟩
  obtain ⟨W,col⟩ := quotient e z o ho tree rows nice diagram I p laws programs inst
    v H T q t D reduction i j P σ hi hj hist b k r g β A C U J γ B Y Z O d Q G X M N P' s π
    act ra rb rq hn hp hs hπ l φ F c.critical.1 c.critical.2 c.support c.extender
    step c.supplier c.parent c.first c.second legal op c.maps shared tests
  obtain ⟨S,ran⟩ := realizedRange zf col
  obtain ⟨L,gl,constants⟩ := realizedConstants z c.second c.less col ran.2
  obtain ⟨K,gk,_,atoms,names⟩ := atomicCopy z ho data hi act rb step c inst col ran.2
  obtain ⟨lower,eval,upper⟩ := truth e z o ho tree rows nice diagram I p laws programs inst
    v H T q t D reduction i j P σ hi hj hist b k r g β A C U J γ B Y Z O d Q G X M N P' s π
    act ra rb rq hn hp hs hπ l φ F images step c.supplier c.parent c.first c.second
    legal op c.maps shared tests W S L K col ran constants gl gk names atoms
  have sq := squareOfNames step c (inst _ _ _ c.parent.2.2.1) lower upper constants names
  have seeds := copySeeds zf step c inst col ran.1 lower eval names
  obtain ⟨subsets,close⟩ := consequences W S L col ran lower eval
  obtain ⟨common,agree,kr⟩ := agreement e z o ho tree rows nice diagram I p laws programs inst
    v H T q t D reduction i j P σ hi hj hist b k r g β A C U J γ B Y Z O d Q G X M N P' s π
    act ra rb rq hn hp hs hπ l φ F images step c.supplier c.parent c.first c.second
    legal op c.maps shared tests W S L K col ran constants gl gk names atoms
    lower eval sq subsets seeds
  have cl := close common
  have inac := inaccessible e z o ho tree rows nice diagram I p laws programs inst
    v H T q t D reduction i j P σ hi hj hist b k r g β A C U J γ B Y Z O d Q G X M N P' s π
    act ra rb rq hn hp hs hπ l φ F images step c.supplier c.parent c.first c.second
    legal op c.maps shared tests W S L K col ran constants gl gk names atoms
    lower eval sq kr common cl subsets
  -- Move both the height and the level along K before restricting its graph.
  obtain ⟨δ,kd⟩ := (gk.1.1.1 d).mp step.cut.1
  obtain ⟨R,kq⟩ := (gk.1.1.1 Q).mp step.cut.2.2.2.2.1
  have elK := inst _ _ _ upper
  have lt := (moveMembership upper elK kr kd).mp step.cut.2.1
  have reg := moveRegular zf ho step.range.1 ran.1 upper elK kd step.cut.2.2.1
  have lev := moveLevel zf step.range.1 ran.1 upper elK kd kq step.cut.2.2.2
  have cut := And.intro kd (And.intro lt (And.intro reg lev))
  obtain ⟨u,rest,values⟩ := restrictCopy zf Q K
  have em := restriction e z o ho tree rows nice diagram I p laws programs inst
    v H T q t D reduction i j P σ hi hj hist b k r g β A C U J γ B Y Z O d Q G X M N P' s π
    act ra rb rq hn hp hs hπ l φ F images step c.supplier c.parent c.first c.second
    legal op c.maps shared tests W S L K col ran constants gl gk names atoms
    lower eval sq kr cl δ R u cut values kq rest
  have elL := inst _ _ _ lower
  have tgt := successorTarget z ho data hi hj rq step c.second inac.1 inac.2.1
    col ran.1 cl lower elL eval reg lev em
  obtain ⟨⟨m,lm,sub⟩,_⟩ := seedBounds zf c.second ran.1 lower elL col eval
  have frag := embeddingFragment ran.1 gl elL lm c.second
  have seg := regularFragment z ho frag cl reg lev lt sub
  have ru := step.range.1 _ step.cut.1 _ step.cut.2.1
  have rQ := subsetsInLevel z step.range.1 step.cut.2.2.2 r step.cut.2.1 r ru (fun _ => id)
  refine ⟨l,φ,F,W,S,L,K,δ,R,u,images,c.first,c.second,legal,col,ran,constants,
    cl,common,sq,cut,values,tgt,⟨?_,(values r φ).mpr ⟨rQ,kr⟩⟩,subsets,inac,seg⟩
  obtain ⟨a,base,ag⟩ := agree
  refine ⟨a,base,fun x hx y => (ag x hx y).trans ?_⟩
  have xQ := levelTrans step.cut.2.2.2 a base.2.2.1 x hx
  exact ⟨fun h => (values x y).mpr ⟨xQ,h⟩,fun h => ((values x y).mp h).2⟩

end PC2D1.FND06.InternalDescentCopy

universe v8_closure_313e83628dc70985_u0
theorem _root_.«PC2D1».«FND06».«InternalDescentCopy».«copy» : _root_.«PC2D1».«FND06».«InternalDescentCopy».«Expected».«copy».{v8_closure_313e83628dc70985_u0} :=
  @_root_.«PC2D1».«FND06».«InternalDescentCopy».«copy_conditional».{v8_closure_313e83628dc70985_u0} (@_root_.«PC2D1».«FND06».«InternalCopyQuotient».«quotient».{v8_closure_313e83628dc70985_u0}) (@_root_.«PC2D1».«FND06».«InternalCopyTruth».«truth».{v8_closure_313e83628dc70985_u0}) (@_root_.«PC2D1».«FND06».«InternalCopyAgreement».«agreement».{v8_closure_313e83628dc70985_u0}) (@_root_.«PC2D1».«FND06».«InternalCopyInaccessible».«inaccessible».{v8_closure_313e83628dc70985_u0}) (@_root_.«PC2D1».«FND06».«InternalCopyRestriction».«restrict».{v8_closure_313e83628dc70985_u0})
