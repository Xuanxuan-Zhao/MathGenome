import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.StoneData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Ultrafilter
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology

universe w
open FirstOrder.Language
open JointFoundations.FND02 (Form L univClause existClause exactSubset existsRange)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Topology JointFoundations.FND07.Stone
open JointFoundations.FND07.Topology.Syntax
namespace JointFoundations.StoneProof
open JointFoundations.BooleanProof
open private FND02.memReal FND02.eqReal FND02.extSet FND02.two FND02.power FND02.unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private BooleanProof.makeGraph BooleanProof.satExact BooleanProof.satAnd BooleanProof.satMem
  BooleanProof.satBin BooleanProof.binF BooleanProof.satEx BooleanProof.satPair from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_01
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))

private def properF (B z o m F : α) : Form α :=
  (subset F B ⊓ (mem o F ⊓
    (ball F (ball (up B) ((BooleanProof.binF (u2 m) v1 v0 v1).imp (mem v0 (u2 F)))) ⊓
     ball F (ball (up F) (univ ((BooleanProof.binF (u3 m) v2 v1 v0).imp (mem v0 (u3 F)))))))) ⊓
    (mem z F).not

private theorem realBin (s : α → M) (f a b t : α) :
    @Formula.Realize L M (interpret E) α (BooleanProof.binF f a b t) s ↔
      boolBinaryValue E (s f) (s a) (s b) (s t) := BooleanProof.satBin s f a b t

private theorem properReal (s : α → M) (B z o m F : α) :
    @Formula.Realize L M (interpret E) α (properF B z o m F) s ↔
      properBoolFilter E (s B) (s z) (s o) (s m) (s F) := by
  let _ := interpret E
  simp only [properF,properBoolFilter,boolFilter,boolLE,boolSubset,subset,ball,
    univClause,Formula.realize_imp,Formula.realize_inf,Formula.realize_not,FND02.memReal,realBin,Option.elim]
  constructor
  · rintro ⟨⟨a,b,c,d⟩,e⟩
    exact ⟨⟨a,b,fun x y hx hy => c x hx y hy,fun x y t hx hy => d x hx y hy t⟩,e⟩
  · rintro ⟨⟨a,b,c,d⟩,e⟩
    exact ⟨⟨a,b,fun x hx y hy => c x y hx hy,fun x hx y hy t => d x y t hx hy⟩,e⟩

private def ultraF (B z o m F : α) : Form α :=
  properF B z o m F ⊓ univ ((properF (up B) (up z) (up o) (up m) v0).imp
    ((subset (up F) v0).imp (FND02.Core.eq v0 (up F))))

private theorem ultraReal (s : α → M) (B z o m F : α) :
    satisfies E (ultraF B z o m F) s ↔ boolUltrafilter E (s B) (s z) (s o) (s m) (s F) := by
  let _ := interpret E
  simp only [satisfies,ultraF,boolUltrafilter,properReal,subset,ball,boolSubset,univClause,
    Formula.realize_imp,Formula.realize_inf,FND02.memReal,FND02.eqReal,Option.elim]

private theorem incidence (H : modelsZF E) (B S : M) : ∃ h, hats E B S h := by
  unfold hats
  apply BooleanProof.makeGraph H (k := 1) (exactSet (mem v0 (u3 0) ⊓ mem v2 v0) v0) ![S]
  · intro a U
    simp only [instanceRel,BooleanProof.satExact,BooleanProof.satAnd,BooleanProof.satMem,Option.elim]
    rfl
  · intro a _
    have h := exactSubset E H (n := 1) (mem (up 0) v0) ![a] S
    simp only [BooleanProof.satMem,Option.elim] at h
    exact h

theorem _root_.JointFoundations.FND07.spectrumExists :
    Specs.JointFoundations.FND07.spectrumExists_type.{w} := by
  intro M _ E H B z o m
  obtain ⟨P,hP⟩ := FND02.power H B
  have cut := exactSubset E H (n := 4) (ultraF (up 0) (up 1) (up 2) (up 3) v0) ![B,z,o,m] P
  simp only [ultraReal,Option.elim] at cut
  obtain ⟨S,hS,_⟩ := cut
  obtain ⟨h,hh⟩ := incidence H B S
  obtain ⟨D,hD,_⟩ := existsRange E H h
  refine ⟨S,h,D,fun F => ?_,hh,hD⟩
  rw [hS]
  exact ⟨And.right,fun u => ⟨(hP F).mpr u.1.1.1,u⟩⟩

private theorem interExists (H : modelsZF E) (U V : M) : ∃! W, intersection E U V W := by
  have h := exactSubset E H (n := 1) (mem v0 (up 0)) ![V] U
  simp only [BooleanProof.satMem,Option.elim] at h
  exact h

private theorem fromBasis (H : modelsZF E) (X D Z : M) (hz : voidSet E Z)
    (sub : familyOn E X D) (top : E X D)
    (meet : ∀ U, E U D → ∀ V, E V D → ∃ W, E W D ∧ intersection E U V W) :
    ∃ T, unionTopology E D T ∧ isBasis E X T D := by
  let _ := interpret E
  obtain ⟨P,hP⟩ := FND02.power H X
  have cut := exactSubset E H (n := 1)
    (ball v0 (bex (u2 0) (mem v1 v0 ⊓ subset v0 v2))) ![D] P
  simp only [satisfies,ball,bex,subset,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,FND02.memReal,Option.elim] at cut
  obtain ⟨T,ht,_⟩ := cut
  have op (U : M) : E U T ↔ incl E U X ∧
      ∀ x, E x U → ∃ V, E V D ∧ E x V ∧ incl E V U := by
    rw [ht,hP]; rfl
  have basic : incl E D T := fun U hu => (op U).mpr
    ⟨sub U hu,fun x hx => ⟨U,hu,hx,fun _ h => h⟩⟩
  have unions : unionTopology E D T := by
    intro U
    constructor
    · intro hu
      have c := exactSubset E H (n := 1) (subset v0 (up 0)) ![U] D
      simp only [satisfies,subset,ball,univClause,Formula.realize_imp,FND02.memReal,Option.elim] at c
      obtain ⟨C,hc,_⟩ := c
      refine ⟨C,fun V hv => ((hc V).mp hv).1,fun x => ⟨fun hx => ?_,?_⟩⟩
      · obtain ⟨V,hv,hxv,i⟩ := ((op U).mp hu).2 x hx
        exact ⟨V,(hc V).mpr ⟨hv,i⟩,hxv⟩
      · rintro ⟨V,hv,hx⟩
        exact ((hc V).mp hv).2 x hx
    · rintro ⟨C,i,c⟩
      apply (op U).mpr
      constructor
      · intro x hx
        obtain ⟨V,hv,hxv⟩ := (c x).mp hx
        exact sub V (i V hv) x hxv
      · intro x hx
        obtain ⟨V,hv,hxv⟩ := (c x).mp hx
        exact ⟨V,i V hv,hxv,fun y hy => (c y).mpr ⟨V,hv,hy⟩⟩
  refine ⟨T,unions,?_,basic,fun U hu => ((op U).mp hu).2⟩
  refine ⟨fun U hu => ((op U).mp hu).1,
    ⟨Z,(op Z).mpr ⟨fun x hx => (hz x hx).elim,fun x hx => (hz x hx).elim⟩,hz⟩,
    basic X top,?_,?_⟩
  · intro C i
    obtain ⟨U,u⟩ := FND02.unionSet H C
    refine ⟨U,(op U).mpr ⟨?_,?_⟩,u⟩
    · intro x hx
      obtain ⟨V,hv,hxv⟩ := (u x).mp hx
      exact ((op V).mp (i V hv)).1 x hxv
    · intro x hx
      obtain ⟨V,hv,hxv⟩ := (u x).mp hx
      obtain ⟨W,hw,hxw,k⟩ := ((op V).mp (i V hv)).2 x hxv
      exact ⟨W,hw,hxw,fun y hy => (u y).mpr ⟨V,hv,k y hy⟩⟩
  · intro U hu V hv
    obtain ⟨W,w,_⟩ := interExists H U V
    refine ⟨W,(op W).mpr ⟨fun x hx => ((op U).mp hu).1 x ((w x).mp hx).1,?_⟩,w⟩
    intro x hx
    obtain ⟨a,b⟩ := (w x).mp hx
    obtain ⟨A,ha,xa,i⟩ := ((op U).mp hu).2 x a
    obtain ⟨B,hb,xb,k⟩ := ((op V).mp hv).2 x b
    obtain ⟨C,hc,c⟩ := meet A ha B hb
    exact ⟨C,hc,(c x).mpr ⟨xa,xb⟩,fun y hy =>
      (w y).mpr ⟨i y ((c y).mp hy).1,k y ((c y).mp hy).2⟩⟩

theorem _root_.JointFoundations.FND07.basisTopology :
    Specs.JointFoundations.FND07.basisTopology_type.{w} := by
  intro M _ E H B z o m j n A S h D s g d
  obtain ⟨hz,ho,hm,_,refl',_,_,glb,_⟩ := A.1.1
  have top : graphValue E h o S := (g.2 o S).mpr
    ⟨ho,fun F => ⟨fun u => ⟨u,((s F).mp u).1.1.2.1⟩,And.left⟩⟩
  obtain ⟨Z,hZ,_⟩ := g.1.1.2 z hz
  have bot : voidSet E Z := by
    intro F hf
    obtain ⟨u,k⟩ := (((g.2 z Z).mp hZ).2 F).mp hf
    exact ((s F).mp u).1.2 k
  have meet : ∀ a b c U V W, boolBinaryValue E m a b c → graphValue E h a U →
      graphValue E h b V → graphValue E h c W → intersection E U V W := by
    intro a b c U V W abc au bv cw F
    obtain ⟨ha,u⟩ := (g.2 a U).mp au
    obtain ⟨hb,v⟩ := (g.2 b V).mp bv
    obtain ⟨hc,w⟩ := (g.2 c W).mp cw
    obtain ⟨ca,cb⟩ := (glb a b c ha hb abc c hc).mp (refl' c hc).1
    rw [u,v,w]
    constructor
    · rintro ⟨f,k⟩
      have upw := ((s F).mp f).1.1.2.2.1
      exact ⟨⟨f,upw c a k ha ca⟩,f,upw c b k hb cb⟩
    · rintro ⟨⟨f,i⟩,_,k⟩
      exact ⟨f,((s F).mp f).1.1.2.2.2 a b c i k abc⟩
  have neg : ∀ a b U V, graphValue E n a b → graphValue E h a U →
      graphValue E h b V → complement E S U V := by
    intro a b U V ab au bv F
    obtain ⟨ha,u⟩ := (g.2 a U).mp au
    rw [((g.2 b V).mp bv).2 F,u]
    by_cases f : E F S
    · have uf := (s F).mp f
      have test := (FND07.ultrafilterTests E H B z o m j n A F uf.1).2.1.mp uf a b ha ab
      simp only [f,true_and,test]
    · simp [f]
  refine ⟨top,⟨Z,hZ,bot⟩,meet,neg,?_⟩
  have sub : familyOn E S D := by
    intro U hu
    obtain ⟨a,au⟩ := (d U).mp hu
    exact fun F hf => ((((g.2 a U).mp au).2 F).mp hf).1
  have closed : ∀ U, E U D → ∀ V, E V D → ∃ W, E W D ∧ intersection E U V W := by
    intro U hu V hv
    obtain ⟨a,au⟩ := (d U).mp hu
    obtain ⟨b,bv⟩ := (d V).mp hv
    obtain ⟨c,hc⟩ := binary H hm ⟨a,((g.2 a U).mp au).1⟩ ⟨b,((g.2 b V).mp bv).1⟩
    obtain ⟨W,cw,_⟩ := g.1.1.2 _ c.property
    exact ⟨W,(d W).mpr ⟨_,cw⟩,meet a b c U V W ((hc _).mpr rfl) au bv cw⟩
  obtain ⟨T,t,basis⟩ := fromBasis H S D Z bot sub ((d S).mpr ⟨o,top⟩) closed
  refine ⟨T,t,basis,fun U hu => ⟨basis.2.1 U hu,sub U hu,?_⟩⟩
  obtain ⟨a,au⟩ := (d U).mp hu
  have ha := ((g.2 a U).mp au).1
  obtain ⟨b,ab,_⟩ := A.2.1.1.2 a ha
  obtain ⟨V,bv,_⟩ := g.1.1.2 b (A.2.2 a b ha ab).1
  exact ⟨V,basis.2.1 V ((d V).mpr ⟨b,bv⟩),neg a b U V ab au bv⟩

private def pointwise (E : M → M → Prop) (op : Prop → Prop → Prop) (U V W : M) :=
  ∀ x, E x W ↔ op (E x U) (E x V)

private def realizesOp (E : M → M → Prop) (B f : M) (op : Prop → Prop → Prop) :=
  ∀ U V W, E U B → E V B → (boolBinaryValue E f U V W ↔ pointwise E op U V W)

private theorem binaryGraph (H : modelsZF E) (B : M) (op : Prop → Prop → Prop)
    (p : Form (Option (Option (Option (Option (Fin 1))))))
    (hp : ∀ a b c d : M, satisfies E p (fun i => i.elim b (fun k => k.elim a
      (fun l => l.elim c (fun q => q.elim d ![B])))) ↔ pointwise E op a b c)
    (closed : ∀ a b, E a B → E b B → ∃ c, E c B ∧ pointwise E op a b c) :
    ∃ f, boolBinaryOp E B f ∧ realizesOp E B f op := by
  obtain ⟨D,hd,_⟩ := FND02.existsProduct E H B B
  let R := fun d c => ∃ a b, kuratowski E a b d ∧ pointwise E op a b c
  have reduce (a b d c : M) (ab : kuratowski E a b d) : R d c ↔ pointwise E op a b c := by
    constructor
    · rintro ⟨u,v,k,t⟩
      obtain ⟨rfl,rfl⟩ := (FND02.pairEquality E H a b u v d d ab k).mp rfl
      exact t
    · exact fun t => ⟨a,b,ab,t⟩
  have total (d : M) (h : E d D) : ∃! c, R d c := by
    obtain ⟨a,ha,b,hb,ab⟩ := (hd d).mp h
    obtain ⟨c,_,hc⟩ := closed a b ha hb
    exact ⟨c,(reduce a b d c ab).mpr hc,fun t ht => FND02.extSet H fun x =>
      ((reduce a b d t ab).mp ht x).trans (hc x).symm⟩
  have real (d c : M) : instanceRel E (exist (exist (pair v1 v0 v3 ⊓ p))) ![B] d c ↔ R d c := by
    simp only [instanceRel,BooleanProof.satEx,BooleanProof.satAnd,BooleanProof.satPair,Option.elim,R]
    exact exists_congr fun a => exists_congr fun b => and_congr_right fun _ => hp a b c d
  obtain ⟨f,g,v⟩ := BooleanProof.makeGraph H _ _ D R real total
  refine ⟨f,⟨D,hd,g,?_⟩,?_⟩
  · intro d t h ht
    obtain ⟨a,ha,b,hb,ab⟩ := (hd d).mp h
    obtain ⟨c,hc,k⟩ := closed a b ha hb
    rw [(total d h).unique ((v d t).mp ht).2 ((reduce a b d c ab).mpr k)]
    exact hc
  · intro a b c ha hb
    constructor
    · rintro ⟨d,ab,t⟩
      exact (reduce a b d c ab).mp ((v d c).mp t).2
    · intro t
      obtain ⟨d,ab,_⟩ := FND02.pairExists E H a b
      exact ⟨d,ab,(v d c).mpr ⟨(hd d).mpr ⟨a,ha,b,hb,ab⟩,(reduce a b d c ab).mpr t⟩⟩

private theorem openUnion (H : modelsZF E) {X T U V : M} (t : isTopology E X T)
    (hu : E U T) (hv : E V T) : ∃ W, E W T ∧ pointwise E Or U V W := by
  obtain ⟨P,p⟩ := FND02.two H U V
  have i : incl E P T := by
    intro A h
    rcases (p A).mp h with rfl|rfl <;> assumption
  obtain ⟨W,hw,w⟩ := t.2.2.2.1 P i
  refine ⟨W,hw,fun x => (w x).trans ?_⟩
  constructor
  · rintro ⟨A,hA,hx⟩
    rcases (p A).mp hA with rfl|rfl
    · exact .inl hx
    · exact .inr hx
  · rintro (h|h)
    · exact ⟨U,(p U).mpr (.inl rfl),h⟩
    · exact ⟨V,(p V).mpr (.inr rfl),h⟩

private theorem clopenOps (H : modelsZF E) {X T U V : M} (t : isTopology E X T)
    (u : isClopen E X T U) (v : isClopen E X T V) :
    (∃ W, isClopen E X T W ∧ pointwise E And U V W) ∧
    (∃ W, isClopen E X T W ∧ pointwise E Or U V W) := by
  obtain ⟨hu,_,A,ha,a⟩ := u
  obtain ⟨hv,_,B,hb,b⟩ := v
  obtain ⟨W,hw,w⟩ := t.2.2.2.2 U hu V hv
  obtain ⟨Y,hy,y⟩ := openUnion H t ha hb
  obtain ⟨P,hp,p⟩ := openUnion H t hu hv
  obtain ⟨Q,hq,q⟩ := t.2.2.2.2 A ha B hb
  refine ⟨⟨W,⟨hw,t.1 W hw,Y,hy,fun x => ?_⟩,w⟩,⟨P,⟨hp,t.1 P hp,Q,hq,fun x => ?_⟩,p⟩⟩
  · rw [y x,a,b,w]; tauto
  · rw [q,a,b,p x]; tauto

omit [Nonempty M] in
private theorem output {B f a b c : M} (op : boolBinaryOp E B f)
    (ha : E a B) (hb : E b B) (v : boolBinaryValue E f a b c) : E c B := by
  obtain ⟨D,d,_,k⟩ := op
  obtain ⟨p,hp,h⟩ := v
  exact k p c ((d p).mpr ⟨a,ha,b,hb,hp⟩) h

omit [Nonempty M] in
private theorem dist {B f g : M} {P Q : Prop → Prop → Prop}
    (fo : boolBinaryOp E B f) (go : boolBinaryOp E B g)
    (fp : realizesOp E B f P) (gq : realizesOp E B g Q)
    (law : ∀ a b c, P a (Q b c) ↔ Q (P a b) (P a c)) : boolDistributes E B f g := by
  intro x y z hx hy hz u v t r hu hv ht hr
  apply (gq v t r (output fo hx hy hv) (output fo hx hz ht)).mpr
  intro a
  rw [(fp x u r hx (output go hy hz hu)).mp hr a,(gq y z u hy hz).mp hu a,
    (fp x y v hx hy).mp hv a,(fp x z t hx hz).mp ht a,law]

private theorem lattice (H : modelsZF E) {X B z m j : M} (sub : familyOn E X B)
    (hz : E z B) (zero : voidSet E z) (top : E X B)
    (mo : boolBinaryOp E B m) (jo : boolBinaryOp E B j)
    (mi : realizesOp E B m And) (ju : realizesOp E B j Or) :
    boolDistribLattice E B z X m j := by
  have le (a b : M) (ha : E a B) (hb : E b B) : boolLE E m a b ↔ incl E a b := by
    refine (mi a b a ha hb).trans ⟨fun k x h => ((k x).mp h).2,fun i x => ?_⟩
    exact ⟨fun h => ⟨h,i x h⟩,And.left⟩
  refine ⟨⟨hz,top,mo,jo,?_,?_,?_,?_,?_⟩,dist mo jo mi ju (by intros; tauto),
    dist jo mo ju mi (by intros; tauto)⟩
  · intro a ha
    exact ⟨(le a a ha ha).mpr (fun _ h => h),(le z a hz ha).mpr (fun x h => (zero x h).elim),
      (le a X ha top).mpr (sub a ha)⟩
  · intro a b ha hb i k
    exact FND02.extSet H fun x => ⟨(le a b ha hb).mp i x,(le b a hb ha).mp k x⟩
  · intro a b c ha hb hc i k
    exact (le a c ha hc).mpr fun x h => (le b c hb hc).mp k x ((le a b ha hb).mp i x h)
  · intro a b c ha hb v t ht
    rw [le t c ht (output mo ha hb v),le t a ht ha,le t b ht hb]
    have w := (mi a b c ha hb).mp v
    exact ⟨fun i => ⟨fun x h => ((w x).mp (i x h)).1,fun x h => ((w x).mp (i x h)).2⟩,
      fun ⟨i,k⟩ x h => (w x).mpr ⟨i x h,k x h⟩⟩
  · intro a b c ha hb v t ht
    rw [le c t (output jo ha hb v) ht,le a t ha ht,le b t hb ht]
    have w := (ju a b c ha hb).mp v
    exact ⟨fun i => ⟨fun x h => i x ((w x).mpr (.inl h)),fun x h => i x ((w x).mpr (.inr h))⟩,
      fun ⟨i,k⟩ x h => ((w x).mp h).elim (i x) (k x)⟩

private theorem negGraph (H : modelsZF E) {X T B : M}
    (b : ∀ U, E U B ↔ isClopen E X T U) :
    ∃ n, graphOn E n B ∧ ∀ U V, E U B → (graphValue E n U V ↔ complement E X U V) := by
  have total (U : M) (hu : E U B) : ∃! V, complement E X U V := by
    obtain ⟨V,_,v⟩ := ((b U).mp hu).2.2
    exact ⟨V,v,fun W w => FND02.extSet H fun x => (w x).trans (v x).symm⟩
  have real (U V : M) : instanceRel E (n := 1) (complementF (u2 0) v1 v0) ![X] U V ↔
      complement E X U V := FND07.complementSemantics E _ _ _ _
  obtain ⟨n,g,k⟩ := BooleanProof.makeGraph H _ _ B (complement E X) real total
  exact ⟨n,g,fun U V hu => (k U V).trans ⟨And.right,fun h => ⟨hu,h⟩⟩⟩

theorem _root_.JointFoundations.FND07.clopenExists :
    Specs.JointFoundations.FND07.clopenExists_type.{w} := by
  intro M _ E H X T t
  let _ := interpret E
  have cut := exactSubset E H (n := 2) (isClosedF (up 0) (up 1) v0) ![X,T] T
  simp only [satisfies,FND07.isClosedSemantics,Option.elim] at cut
  obtain ⟨B,hB,_⟩ := cut
  have b : ∀ U, E U B ↔ isClopen E X T U := hB
  have sub : familyOn E X B := fun U hu => ((b U).mp hu).2.1
  obtain ⟨z,hz,zero⟩ := t.2.1
  have bot : E z B := (b z).mpr ⟨hz,t.1 z hz,X,t.2.2.1,fun x =>
    ⟨fun h => ⟨h,zero x⟩,And.left⟩⟩
  have top : E X B := (b X).mpr ⟨t.2.2.1,fun _ h => h,z,hz,fun x =>
    ⟨fun h => (zero x h).elim,fun h => (h.2 h.1).elim⟩⟩
  obtain ⟨m,mo,mi⟩ := binaryGraph H B And (intersectionF v1 v0 v2)
    (by intro a b c d; exact FND07.intersectionSemantics E _ _ _ _)
    (by
      intro a b' ha hb
      obtain ⟨c,hc,k⟩ := (clopenOps H t ((b a).mp ha) ((b b').mp hb)).1
      exact ⟨c,(b c).mpr hc,k⟩)
  obtain ⟨j,jo,ju⟩ := binaryGraph H B Or (exactSet (mem v0 v2 ⊔ mem v0 v1) v2)
    (by
      intro a b c d
      simp only [satisfies,exactSet,univClause,Formula.realize_iff,Formula.realize_sup,
        FND02.memReal,Option.elim,pointwise])
    (by
      intro a b' ha hb
      obtain ⟨c,hc,k⟩ := (clopenOps H t ((b a).mp ha) ((b b').mp hb)).2
      exact ⟨c,(b c).mpr hc,k⟩)
  obtain ⟨n,g,k⟩ := negGraph H b
  refine ⟨B,z,m,j,n,b,zero,⟨lattice H sub bot zero top mo jo mi ju,g,?_⟩,mi,ju,k⟩
  intro U V hu v
  have u := (b U).mp hu
  have c := (k U V hu).mp v
  have hv : E V B := by
    obtain ⟨W,hw,w⟩ := u.2.2
    have e := FND02.extSet H fun x => (c x).trans (w x).symm
    subst W
    refine (b V).mpr ⟨hw,t.1 V hw,U,u.1,fun x => ?_⟩
    rw [c]
    have i := sub U hu x
    tauto
  refine ⟨hv,(mi U V z hu hv).mpr (fun x => ?_),(ju U V X hu hv).mpr (fun x => ?_)⟩
  · rw [c]
    have := zero x
    tauto
  · rw [c]
    have := sub U hu x
    tauto

theorem _root_.JointFoundations.FND07.evaluationExists :
    Specs.JointFoundations.FND07.evaluationExists_type.{w} := by
  intro M _ E H X T B z m j n A
  obtain ⟨b,zero,alg,mi,_,neg⟩ := A
  obtain ⟨e,g⟩ := incidence H X B
  refine ⟨e,g,?_⟩
  intro x F xf
  obtain ⟨hx,f⟩ := (g.2 x F).mp xf
  have p : properBoolFilter E B z X m F := by
    refine ⟨⟨fun a ha => ((f a).mp ha).1,(f X).mpr ⟨alg.1.1.2.1,hx⟩,?_,?_⟩,
      fun h => zero x ((f z).mp h).2⟩
    · intro U V hu hv le
      obtain ⟨a,i⟩ := (f U).mp hu
      exact (f V).mpr ⟨hv,((((mi U V U a hv).mp le) x).mp i).2⟩
    · intro U V W hu hv w
      obtain ⟨a,i⟩ := (f U).mp hu
      obtain ⟨c,k⟩ := (f V).mp hv
      exact (f W).mpr ⟨output alg.1.1.2.2.1 a c w,((mi U V W a c).mp w x).mpr ⟨i,k⟩⟩
  apply (FND07.ultrafilterTests E H B z X m j n alg F p).2.1.mpr
  intro U V hu v
  rw [f V,f U,(neg U V hu).mp v x]
  simp [hu,hx,(alg.2.2 U V hu v).1]

end JointFoundations.StoneProof

namespace JointFoundations.FND07
abbrev spectrum := @Stone.spectrum
abbrev hats := @Stone.hats
abbrev unionTopology := @Stone.unionTopology
abbrev stoneSpace := @Stone.stoneSpace
abbrev clopenAlgebra := @Stone.clopenAlgebra
abbrev evaluation := @Stone.evaluation
end JointFoundations.FND07
