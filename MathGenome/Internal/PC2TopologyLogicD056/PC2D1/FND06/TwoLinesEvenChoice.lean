import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TwoLinesEvenChoice
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FixedDelta
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c3
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09e1
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EvenRound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TwoLinesOddExtension
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.TwoLinesEvenChoice
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity PreExtender FixedDelta OddRound
open EvenRound D01_09e3 TwoLinesOddExtension
open Reflection ClassRec D01_09c1 ExtenderTruth ExtenderTruth.Codes FirstOrder.Language
open private HierarchyProof.closedApp HierarchyProof.closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private power two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
universe u

variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {S D Y : Iteration.Stage.{u}} {e : Iteration.Active S D Y}
  {s : S.X → M} {p : D.X → M} {q : Y.X → M}

private theorem levels (Z : SetTheory.models W.r Core.ZFC) {τ : M} (it : Inacc W τ) :
    ∃ K, StageFacts W.r τ K := by
  obtain ⟨r,t,w⟩ := cumulativeHierarchy.{u}
  have h := w W.r (fun σ u => Z σ (.inr u)) Fin.elim0
  obtain ⟨K,hK,_⟩ := h.2.2.1 τ (TypeArchive.cardinalOfInacc it).1.1
  refine ⟨K,stageFacts Z it h ?_ hK⟩
  intro α x y
  exact ⟨Fin 2,inferInstance,HierarchyProof.closedApp r 0 1,![.inl x,.inl y],
    fun _ => HierarchyProof.closedReal r 0 1 _⟩

/-- The representative's entire graph is small in the root, even for
a predecessor which does not contain the supplier's extender. -/
private theorem graphBound (H : RealStep (V := base W) e s p q)
    {a U} (f : Fn e.B) (into : ∀ i, D.r (value f i) a)
    (cover : ∀ x y z, W.r x (p e.B.cut) → W.r y (p a) → kuratowski W.r x y z → W.r z U) :
    setIncl W.r (p f.val) U := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := (H.parent.members _ _).mp hz
  have gf := parentGraph e f
  obtain ⟨x,hx,y,xy⟩ := gf.2 _ hv
  obtain ⟨i,rfl⟩ := coord e x hx
  obtain rfl := (gf.1.2 _ hx).unique ⟨_,hv,xy⟩ (parentVal e f i)
  exact cover _ _ _ (H.parent.mem.mpr hx) (H.parent.mem.mpr (into i)) (H.parent.pair xy)

set_option maxHeartbeats 1000000 in
theorem smallImage (Z : SetTheory.models W.r Core.ZFC)
    (H : RealStep (V := base W) e s p q)
    (cl : Def₂ W.r (fun x y => ∃ z, p z = x ∧ q (e.map z) = y))
    {d} (it : Inacc W (p d)) (hs : W.r (s e.B.support) (p d))
    {a z} (ha : D.r a d) (hz : D.r z a) (oa : isOrdSet D.r a) :
    W.r (q (e.map a)) (p d) := by
  have F : modelsZF W.r := fun σ h => Z σ (.inr h)
  have ini := (TypeArchive.cardinalOfInacc it).1
  have mc : W.r (p e.B.cut) (p d) := by
    rw [H.cut]
    exact ini.1.1 _ hs _ (H.supplier.mem.mpr (by rw [← e.supply]; exact e.B.lt))
  obtain ⟨K,hK⟩ := levels Z it
  obtain ⟨U,hU,pack⟩ := envelope F hK.closed (hK.incl _ mc) (hK.incl _ (H.parent.mem.mpr ha))
  obtain ⟨B,hB⟩ := power F U
  obtain ⟨C,hC,put⟩ := envelope F hK.closed (hK.closed.pow hU hB) (hK.incl _ hs)
  let code := fun x t => W.r t C ∧ ∃ f b w, kuratowski W.r f b t ∧
    (∃ v, p v = f ∧ q (e.map v) = w) ∧ graphValue W.r w b x ∧ ∀ y, graphValue W.r w b y → y = x
  have dc : Def₂ W.r code := by
    intro α x t
    unfold code
    repeat' first | apply memC | apply graphD | apply pairD | apply cl | apply Reflection.D.all | apply Reflection.D.imp | apply D01_09a1.equalD | apply Reflection.D.and | apply Reflection.D.ex
  by_contra bad
  have oj : isOrdSet W.r (q (e.map a)) := H.target.ord F
    ((ordinalRealize Y.r (fun _ => e.map a) ()).2.1.mp
    ((FiniteClosure.activeElementary e (Core.ordinal (0 : Fin 1)) (fun _ => a)).mp
      ((ordinalRealize D.r (fun _ => a) ()).2.1.mpr oa)))
  have sub : setIncl W.r (p d) (q (e.map a)) := by
    have cmp := ordinalComparison _ F _ _ ini.1 oj
    exact cmp.2.2.2.1.mpr (cmp.1.elim Or.inl (fun h => h.elim Or.inr (fun l => (bad l).elim)))
  have total (x) (hx : W.r x (p d)) : ∃ t, code x t := by
    obtain ⟨v,hv,rfl⟩ := (H.target.members _ _).mp (sub _ hx)
    obtain ⟨f,b,rfl,into⟩ := bounded e a v hv z hz
    obtain ⟨i,hi⟩ := two F (p f.val) (p f.val)
    obtain ⟨j,hj⟩ := two F (p f.val) (s b.val)
    obtain ⟨t,ht⟩ := two F i j
    have k : kuratowski W.r (p f.val) (s b.val) t := ⟨i,hi,j,hj,ht⟩
    have mb := H.supplier.mem.mpr (show S.r b.val e.B.support by rw [← e.supply]; exact b.property)
    exact ⟨t,put _ _ _ ((hB _).mpr (graphBound H f into pack)) mb k,
      _,_,_,k,⟨_,rfl,rfl⟩,((evaluate H).2 f b _).mpr rfl,fun y => ((evaluate H).2 f b y).mp⟩
  obtain ⟨g,hg,val⟩ := Factor.Tree.select F (Z _ (.inl rfl)) _ code dc total
  refine noCover F ini hK hC ⟨g,hg,fun x t h => (val x t h).1,?_⟩
  intro x y t hx hy
  obtain ⟨_,_,_,_,k,⟨f,rfl,rfl⟩,_,uniq⟩ := val x t hx
  obtain ⟨_,_,_,_,l,⟨v,rfl,rfl⟩,gy,_⟩ := val y t hy
  obtain ⟨eq,rfl⟩ := ChangeBase.pairUnique k l
  obtain rfl := H.parent.inj eq
  exact (uniq _ gy).symm

private theorem noDrop (F : modelsZF W.r)
    (H : RealStep (V := base W) e s p q)
    (cl : Def₂ W.r (fun x y => ∃ z, p z = x ∧ q (e.map z) = y))
    (a : D.X) : ¬ W.r (q (e.map a)) (p a) := by
  let bad := fun x => ∃ y, (∃ z, p z = x ∧ q (e.map z) = y) ∧ W.r y x
  have hd : Reflection.D W.r (fun v : Unit → M => bad (v ())) :=
    Reflection.D.ex ((cl (some ()) none).and (Reflection.D.mem W.r none (some ())))
  suffices ¬ bad (p a) from fun h => this ⟨_,⟨a,rfl,rfl⟩,h⟩
  refine D01_09c2.setInduction F (P := fun x => ¬ bad x) hd.neg ?_ _
  rintro _ ih ⟨_,⟨x,rfl,rfl⟩,hx⟩
  obtain ⟨y,hy,eq⟩ := (H.parent.members _ _).mp hx
  apply ih _ (H.parent.mem.mpr hy)
  refine ⟨_,⟨y,rfl,rfl⟩,?_⟩
  rw [eq]
  exact H.target.mem.mpr ((memMap e _ _).mp hy)

set_option maxHeartbeats 1000000 in
theorem fixedInaccessibleStep (Z : SetTheory.models W.r Core.ZFC)
    (Zp : SetTheory.models D.r Core.ZFC)
    (H : RealStep (V := base W) e s p q)
    (cl : Def₂ W.r (fun x y => ∃ z, p z = x ∧ q (e.map z) = y))
    {d} (it : Inacc W (p d)) (hs : W.r (s e.B.support) (p d))
    (ip : Core.satisfies D.r (Core.stronglyInaccessible ()) (fun _ => d)) :
    q (e.map d) = p d := by
  have F : modelsZF W.r := fun σ h => Z σ (.inr h)
  have G : modelsZF D.r := fun σ h => Zp σ (.inr h)
  have od := (TypeArchive.cardinalOfInacc it).1.1
  let _ := Core.interpret D.r
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at ip
  obtain ⟨inf,reg⟩ := (cofinalRealize D.r (fun _ => d) () ()).2.2.mp ip.1.1
  obtain ⟨ini,o,ho,so⟩ := (sizeRealize D.r (fun _ => d) () ()).2.2.2.mp inf
  have oj : isOrdSet W.r (q (e.map d)) := H.target.ord F
    ((ordinalRealize Y.r (fun _ => e.map d) ()).2.1.mp
    ((FiniteClosure.activeElementary e (Core.ordinal (0 : Fin 1)) (fun _ => d)).mp
      ((ordinalRealize D.r (fun _ => d) ()).2.1.mpr ini.1)))
  rcases (ordinalComparison _ F _ _ oj od).1 with lt|eq|gt
  · exact (noDrop F H cl _ lt).elim
  · exact eq
  have kd : D.r e.B.cut d := by
    apply H.parent.mem.mp
    rw [H.cut]
    exact od.1 _ hs _ (H.supplier.mem.mpr (by rw [← e.supply]; exact e.B.lt))
  obtain ⟨x,hx,ex⟩ := (H.target.members _ _).mp gt
  obtain ⟨g,y,rfl,hg⟩ := bounded e d x hx _ kd
  have gr := parentGraph e g
  obtain ⟨a,ha,bd⟩ := shortSequenceBound D.r G (Zp _ (.inl rfl)) d o ini ho so reg
    _ _ kd gr (by
      intro i v hv
      have hi := (gr.1.1 i).mpr ⟨v,hv⟩
      obtain ⟨j,rfl⟩ := coord e i hi
      rw [(gr.1.2 _ hi).unique hv (parentVal e g j)]; exact hg j)
  have ga (i) := bd _ _ (parentVal e g i)
  have m : Y.r (e.repr (name e.F e.rank (g,y))) (e.map a) := by
    let b : e.B.Lg := ⟨e.B.κ,e.B.lt⟩
    apply (e.iso (Core.mem (0 : Fin 2) 1) ![name e.F e.rank (g,y),
      name e.F e.rank (e.const a,b)]).mp
    apply ((laws e.fragment e.F e.rank).member _ _).mpr
    apply (memIff e.fragment e.F _ _).mpr
    apply (bigTrue e.F).mono
    intro w _
    change e.B.s (value g (w y)) (value (e.const a) (w b))
    rw [e.parent,e.constant]
    exact ga _
  obtain ⟨w,_⟩ := (bigTrue e.F).point
  have small := smallImage Z H cl it hs ha (ga (w y)) (ordMember ini.1 ha)
  have l : W.r _ (q (e.map a)) := H.target.mem.mpr m
  rw [ex] at l
  exact (noSelf F _ (od.1 _ small _ l)).elim

private theorem activeMap {i k} (b : Iteration.Step i k S D Y)
    (h : b.data = some e) : k ≤ i ∧ b.map = e.map := by
  cases b with
  | pad => cases h
  | use le a =>
    cases Option.some.inj h
    exact ⟨le,rfl⟩

private theorem modelsAt (Z : SetTheory.models W.r Core.ZFC)
    {j : M → D.X} (el : SetTheory.elementary W.r D.r j) :
    SetTheory.models D.r Core.ZFC := by
  intro σ h
  have t := el (Formula.relabel Empty.elim σ : TupleForm 0) default
  simp only [Core.satisfies,Formula.realize_relabel] at t
  rw [Subsingleton.elim ((j ∘ (default : Fin 0 → M)) ∘ Empty.elim) default,
    Subsingleton.elim ((default : Fin 0 → M) ∘ Empty.elim) default] at t
  exact t.mp (Z σ h)

/-- Arbitrarily high root inaccessibles can be used as common coordinates
once they exceed the supports. No converse to downward absoluteness is used. -/
theorem fixedInaccessible (Z : SetTheory.models W.r Core.ZFC)
    {n} (B : ThroughOdd W P n) {τ} (it : Inacc W τ)
    (high : ∀ j c, B.t.At j c → W.r (B.p j c.B.support) τ)
    (i : ℕ) (hi : i ≤ 2*n+1) : B.p i (B.j i τ) = τ := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact B.root _
    | 1 => exact B.duplicate _
    | i+2 =>
      obtain ⟨c,hc⟩ := B.active (i+1) (by omega) hi
      obtain ⟨H,_,_,cl⟩ := B.steps _ _ hc
      obtain ⟨r,hr⟩ := hc
      obtain ⟨le,mp⟩ := activeMap _ hr
      have prev := ih _ (Nat.lt_succ_of_le le) (by omega)
      have el : SetTheory.elementary W.r (B.t.M (B.t.parent (i+1))).r (B.j (B.t.parent (i+1))) := B.elem _ (by omega)
      rw [← B.coherent _ r,mp]
      have ip := el (Formula.relabel (fun _ => (0 : Fin 1)) (Core.stronglyInaccessible ()))
        (fun _ => τ)
      simp only [Core.satisfies,Formula.realize_relabel] at ip
      refine Eq.trans (fixedInaccessibleStep Z (modelsAt (D := B.t.M (B.t.parent (i+1))) Z el)
        H cl ?_ ?_ (ip.mp it)) prev
      · rwa [prev]
      · rw [prev]
        exact high _ _ ⟨r,hr⟩

variable {n : ℕ} {A : M}

/-- A single bound suffices for all earlier supports, even when
the last edge jumps across several of them. -/
theorem supportBound (h : assumptions W P A) (B : ThroughOdd W P n)
    {β} (bd : W.r β P.δ) :
    ∃ α, W.r α P.δ ∧ W.r β α ∧ ∀ j c, B.t.At j c → W.r (B.p j c.B.support) α := by
  have od := h.1.1.1
  have more := (WoodinSize.size W.r (zfc h) P.δ h.1).2
  suffices aux : ∀ m : ℕ, ∃ α, W.r α P.δ ∧ W.r β α ∧
      ∀ j, j < m → ∀ c, B.t.At j c → W.r (B.p j c.B.support) α by
    obtain ⟨α,ad,ba,b⟩ := aux (2*n+1)
    exact ⟨α,ad,ba,fun j c hc => b j hc.choose c hc⟩
  intro m
  induction m with
  | zero =>
    obtain ⟨a,ba,ad,_⟩ := more _ bd
    exact ⟨a,ad,ba,by intros; omega⟩
  | succ m ih =>
    obtain ⟨a,ad,ba,b⟩ := ih
    by_cases active : ∃ c, B.t.At m c
    · obtain ⟨c,hc⟩ := active
      have sd := (B.steps _ _ hc).2.2.1
      have both : ∃ l, W.r l P.δ ∧ W.r a l ∧ W.r (B.p m c.B.support) l := by
        rcases (ordinalComparison _ (zf h) _ _ (ordMember od ad) (ordMember od sd)).1 with l|eq|l
        · obtain ⟨x,sx,xd,_⟩ := more _ sd
          exact ⟨x,xd,(ordMember od xd).1 _ sx _ l,sx⟩
        · obtain ⟨x,ax,xd,_⟩ := more _ ad
          exact ⟨x,xd,ax,eq ▸ ax⟩
        · obtain ⟨x,ax,xd,_⟩ := more _ ad
          exact ⟨x,xd,ax,(ordMember od xd).1 _ ax _ l⟩
      obtain ⟨l,ld,al,sl⟩ := both
      have tr := (ordMember od ld).1 _ al
      refine ⟨l,ld,tr _ ba,?_⟩
      intro j hj d hd
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
      · obtain ⟨r,hr⟩ := hc
        obtain ⟨r',hr'⟩ := hd
        obtain rfl := Option.some.inj (hr.symm.trans hr')
        exact sl
      exact tr _ (b _ lt _ hd)
    refine ⟨a,ad,ba,?_⟩
    intro j hj d hd
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
    · exact (active ⟨_,hd⟩).elim
    exact b _ lt _ hd

theorem commonCoordinates (h : assumptions W P A) (B : ThroughOdd W P n)
    {β} (bd : W.r β P.δ) :
    ∃ τ, W.r β τ ∧ W.r τ P.δ ∧ Inacc W τ ∧
      ∀ i, i ≤ 2*n+1 → B.p i (B.j i τ) = τ ∧
        Core.satisfies (B.t.M i).r (Core.stronglyInaccessible ()) (fun _ => B.j i τ) := by
  obtain ⟨a,ad,ba,above⟩ := supportBound h B bd
  obtain ⟨τ,at',td,mt⟩ := (WoodinSize.size W.r (zfc h) P.δ h.1).2 a ad
  have it : Inacc W τ := Measure.stronglyInaccessible W.r (zfc h) τ mt
  have tr := (ordMember h.1.1.1 td).1 _ at'
  refine ⟨τ,tr _ ba,td,it,fun i hi =>
    ⟨fixedInaccessible (zfc h) B it (fun j c hc => tr _ (above j c hc)) i hi,?_⟩⟩
  have ip := B.elem i hi (Formula.relabel (fun _ => (0 : Fin 1)) (Core.stronglyInaccessible ()))
    (fun _ => τ)
  simp only [Core.satisfies,Formula.realize_relabel] at ip
  exact ip.mp it

/-- Root elasticity can be imposed simultaneously with fixation. This
works for a tuple in the root. The tuple of a new odd realization need
not itself be the image of a root tuple. -/
theorem rootElastic (h : assumptions W P A) (B : ThroughOdd W P n)
    {C : M → TypeRecords.Stage M} (hc : Hierarchy W C)
    {η} (o : IsOrdinal W.r η) (de : W.r P.δ η)
    {m} (x : Fin m → M) (hx : ∀ i, inV W (x i) η)
    {β} (bd : W.r β P.δ) :
    ∃ τ, W.r β τ ∧ W.r τ P.δ ∧ Inacc W τ ∧
      (∀ i, i ≤ 2*n+1 → B.p i (B.j i τ) = τ) ∧
      ∃ l b, Internal.Succ W η l ∧ TypeRecords.Realizes W C l P.δ x ⟨τ,b⟩ ∧
        TypeRecords.Elastic W (⟨τ,b⟩ : Fields M m) := by
  obtain ⟨a,ad,ba,above⟩ := supportBound h B bd
  obtain ⟨τ,lt,td,it,r⟩ := D01_09c3.unbounded W (zfc h) C hc P.δ η h.1 o de x hx a ad
  have tr := (ordMember h.1.1.1 td).1 _ lt
  exact ⟨τ,tr _ ba,td,it,fixedInaccessible (zfc h) B it (fun j c hc => tr _ (above j c hc)),r⟩

/-- The two frozen premises give the complete local round. The common
coordinates above its domain are separate witnesses. -/
theorem localRound (odd : TwoLinesOddExtension.expected.{u}) (step : EvenRound.stepExpected.{u}) :
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ (s : List (Letter W P)) (d : Diagram W P T R s) (_hD : PrefixAgreement.Rounds W d.D.t d.D.p) (m h : ℕ) (z t v : M),
    Prepared d L m h z t v →
    ∃ B U V G q κ b K b' g u, OddExtension d L L₁ Γ m h z t B U V G q κ b K b' g u ∧
    let n := s.length
    let k := h+1
    let i := 2*n
    let a := i+1
    let E := B.t.M i
    let O := B.t.M a
    let J := B.j a
    let I := B.j i
    ∃ r r' τ d η, flat U (U.num (k+2)) κ b (U.num (k+1)) r ∧
      B.p i r = B.p a r' ∧ Internal.Elastic V (V.num (k+1)) r' ∧
      twoBelow V η (J L) ∧ aboveOmega V K τ ∧ V.r τ (J P.δ) ∧ Inacc V τ ∧ (∃ σ, W.r (B.p a τ) σ ∧ W.r σ P.δ ∧ Inacc W σ ∧
        ∀ j, j ≤ 2*n+1 → B.p j (B.j j σ) = σ ∧
          Core.satisfies (B.t.M j).r (Core.stronglyInaccessible ()) (fun _ => B.j j σ)) ∧
      Internal.Elastic V (V.num (k+2)) d ∧
      realized V (image P J) G (J z) (J t) (V.num k) (J L) η g τ d ∧
      Exceeds V G (J P.δ) (D01_09c5.keep (k+1)) ⟨τ,d⟩ ⟨K,r'⟩ ∧
    ∃ (Y : Iteration.Stage.{u}) (e : Iteration.Active O E Y) (y : Y.X → M),
      RealStep (V := base W) e (B.p a) (B.p i) y ∧ e.Nice ∧
      inV V e.E.graph (J P.δ) ∧ e.B.cut = κ ∧ e.B.κ = K ∧ aboveOmega V τ e.B.support ∧
      W.r P.θ (B.p a e.B.κ) ∧ W.r (B.p a e.B.support) P.δ ∧
      (∀ j c, B.t.At j c → Iteration.Smaller (S := B.t.M j) (T := O) c.B.support e.B.support) ∧
      (∀ c, B.t.At i c → Iteration.Smaller (S := O) (T := E) e.B.κ c.B.support) ∧
      SetTheory.elementary E.r Y.r e.map ∧
      Reflection.Def₂ W.r (fun x z => ∃ w, B.p i w = x ∧ y (e.map w) = z) ∧
      Reflection.D W.r (fun s : Unit → M => ∃ w, y w = s ()) ∧
      let F := e.map ∘ I
      y (F P.δ) = P.δ ∧ Restrictions (base W) (base W) id (y ∘ F) ∧
      y (e.map q) = B.p i q ∧
      (∀ j x w, graphValue U.r q j (U.pair x w) → y (e.map w) = B.p i w) ∧
      ∃ Z : World Y.X, Z.r = Y.r ∧ ∃ C : {A // Hierarchy Z A}, Defined Z C ∧
      ∃ τ' d', y τ' = B.p a τ ∧ y d' = B.p a d ∧
        graphValue Z.r (F Γ) (e.map q) (Internal.pack Z (Z.num (k+2)) (e.map κ) (e.map b)) ∧
        flat Z (Z.num (k+2)) (e.map κ) (e.map b) (Z.num (k+1)) (e.map r) ∧
        response Z (image P F) C (Z.num (k+1)) (Z.num (k+2)) (e.map κ) (e.map r) τ' d' ∧
        ∀ x, W.r x P.X → ∃ q', cut Z.r q' (Z.num n) (e.map q) ∧ graphOn Z.r q' (Z.num (n+1)) ∧
          graphValue Z.r q' (Z.num n) (Z.pair (F x) (Internal.pack Z (Z.num (k+2)) τ' d')) ∧
          Z.r q' (F R) := by
  intro M _ W P H dh A ha T L L₁ R Γ lt ind con s d hD m h z t v prep
  obtain ⟨B,U,V,G,q,κ,b,K,b',g,u,ext⟩ :=
    odd W P H dh A ha T L L₁ R Γ lt ind con s d hD m h z t v prep
  refine ⟨B,U,V,G,q,κ,b,K,b',g,u,ext,?_⟩
  obtain ⟨_,_,_,_,_,_,eu,ev,dg,qr,qn,_,req,ck,cb,bd,_,_,real⟩ := ext
  let a := 2*s.length+1
  obtain ⟨r,r',τ,c,η,fl,pr,er,two,above,td,it,rest⟩ :=
    step W P H dh A ha T L L₁ R Γ lt ind con s.length (h+1) B U V eu ev G dg
      q κ b K b' (B.j a z) (B.j a t) g qr qn req ck cb bd real
  have low : W.r (B.p a τ) P.δ := by
    rw [← B.delta a le_rfl]
    apply (B.view a le_rfl).mem.mpr
    rw [ev] at td
    exact td
  exact ⟨r,r',τ,c,η,fl,pr,er,two,above,td,it,commonCoordinates ha B low,rest⟩


section Families
open D01_09c2 TypeArchive

/-- Evaluating a row at a second index yields another entry of the
flattened family, whenever the second evaluation is single valued. -/
def Flattens {N : Type u} (r : N → N → Prop) (β f g : N) : Prop :=
  ∀ i b v y, r i β → r b β → graphValue r f i v → graphValue r v b y →
    (∀ z, graphValue r v b z → z = y) → ∃ k, r k β ∧ graphValue r g k y

private theorem flatFormula {α : Type} (β f g : α) :
    Uniform.U.{u} (fun W t => Flattens W.r (t β) (t f) (t g)) := by
  unfold Flattens
  repeat' first | apply Uniform.mem | apply Uniform.gv | apply Uniform.eq |
    apply Uniform.U.and | apply Uniform.U.imp | apply Uniform.U.all | apply Uniform.U.ex

/-- Coding two indices into one keeps the index bound unchanged. -/
theorem flattenFamily (Z : SetTheory.models W.r Core.ZFC)
    {β f} (ib : Inacc W β) (gf : graphOn W.r f β) :
    ∃ g, graphOn W.r g β ∧ Flattens W.r β f g := by
  obtain ⟨ini,inf⟩ := cardinalOfInacc ib
  obtain ⟨c,T,_⟩ := indexing W Z _ ini inf
  let hit := fun k y => ∃ i b v, Index W c i b k ∧ graphValue W.r f i v ∧
      graphValue W.r v b y ∧ ∀ z, graphValue W.r v b z → z = y
  have di {α : Type} (a b k : α) :
      Reflection.D W.r (fun t => Index W c (t a) (t b) (t k)) := by
    exact dIndex (fun σ h => Z σ (.inr h)) c a b k
  have dh : Def₂ W.r hit := by
    intro α k y
    unfold hit
    repeat' first | apply di | apply graphC | apply graphD | apply deq |
      apply Reflection.D.and | apply Reflection.D.imp | apply Reflection.D.ex | apply Reflection.D.all
  let choose := fun k y => (∃ z, hit k z) → hit k y
  have dc : Def₂ W.r choose := by
    intro α k y
    exact (Reflection.D.ex (dh (some k) none)).imp (dh k y)
  have tot (k) (_ : W.r k β) : ∃ y, choose k y := by
    by_cases h : ∃ z, hit k z
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨k,fun a => (h a).elim⟩
  obtain ⟨g,gg,sel⟩ := Factor.Tree.select (fun σ h => Z σ (.inr h)) (Z _ (.inl rfl)) β choose dc tot
  refine ⟨g,gg,?_⟩
  intro i b v y hi hb vi yb uniq
  obtain ⟨k,ki,hk⟩ := T.total hi hb
  obtain ⟨w,gw⟩ := (gg.1.1 k).mp hk
  obtain ⟨i',b',v',ki',vi',wb,_⟩ := sel _ _ gw ⟨y,i,b,v,ki,vi,yb,uniq⟩
  obtain ⟨rfl,rfl⟩ := T.inj ki ki'
  obtain rfl := (gf.1.2 _ hi).unique vi vi'
  exact ⟨k,hk,uniq w wb ▸ gw⟩

private theorem flattenAt (Z : SetTheory.models W.r Core.ZFC)
    {j : M → Y.X} (el : SetTheory.elementary W.r Y.r j)
    {β f g} (fl : Flattens W.r β f g) : Flattens Y.r (j β) (j f) (j g) := by
  have Z' := modelsAt (D := Y) Z el
  obtain ⟨U,eu⟩ := D01_09c3.worldOf (r := Y.r) (fun σ h => Z' σ (.inr h))
  have zu : SetTheory.models U.r Core.ZFC := eu.symm ▸ Z'
  obtain ⟨φ,hφ⟩ := flatFormula.{u} (0 : Fin 3) 1 2
  rw [← eu]
  apply (hφ U zu (j ∘ ![β,f,g])).mp
  rw [eu]
  exact (el φ _).mp ((hφ W Z ![β,f,g]).mpr fl)

/-- The seed here is in the target stage. Its ambient coordinate is
the supplier's ordinal, so a fixed bound on the support bounds it too. -/
theorem seedEvaluation (H : RealStep (V := base W) e s p q) (x : Y.X) :
    ∃ f b, W.r (q b) (s e.B.support) ∧ graphValue Y.r (e.map f) b x ∧
      ∀ y, graphValue Y.r (e.map f) b y → y = x := by
  obtain ⟨⟨_,⟨⟨f,k⟩,rfl⟩⟩,rfl⟩ := e.repr.surjective x
  have ev := (evaluate H).2 f k
  obtain ⟨b,v,hb,hv,gv⟩ := H.target.pull ((ev _).mpr rfl)
  obtain rfl := H.target.inj hv
  refine ⟨f.val,b,?_,gv,?_⟩
  · rw [hb]
    exact H.supplier.mem.mpr (by rw [← e.supply]; exact k.property)
  intro y hy
  apply H.target.inj
  apply (ev _).mp
  rw [← hb]
  exact H.target.graph hy

def Represented {N : Type u} (W : World M) (r : N → N → Prop)
    (j : M → N) (β : M) (x : N) :=
  ∃ f, graphOn W.r f β ∧ ∃ i, r i (j β) ∧ graphValue r (j f) i x

private theorem rootFamily (Z : SetTheory.models W.r Core.ZFC)
    {j : M → Y.X} {y : Y.X → M} (view : View (base W) Y y)
    (el : SetTheory.elementary W.r Y.r j) (root : ∀ x, y (j x) = x)
    {β z} (hz : W.r z β) (x : Y.X) : Represented W Y.r j β x := by
  let R := fun (_ v : M) => v = y x
  have dr : Def₂ W.r R := by
    intro α _ v
    exact (deq W.r true false).sub (fun b => if b then .inl v else .inr (y x))
  obtain ⟨f,gf,sf⟩ := Factor.Tree.select (fun σ h => Z σ (.inr h)) (Z _ (.inl rfl)) β R dr
    (fun _ _ => ⟨_,rfl⟩)
  obtain ⟨a,ga⟩ := (gf.1.1 z).mp hz
  have eq : j a = x := view.inj ((root a).trans (sf z a ga))
  refine ⟨f,gf,j z,(el (Core.mem (0 : Fin 2) 1) ![z,β]).mp hz,?_⟩
  rw [← eq]
  exact (evalReal Y.r (0 : Fin 3) 1 2 (j ∘ ![f,z,a])).mp
    ((el (Core.eval (0 : Fin 3) 1 2) ![f,z,a]).mp
      ((evalReal W.r (0 : Fin 3) 1 2 ![f,z,a]).mpr ga))

/-- Every element at any stage occurs in the image of a root family
indexed by the same small ordinal. In particular this applies to the
new witness string, even if the string is outside the embedding range. -/
theorem representedAt (Z : SetTheory.models W.r Core.ZFC) (B : ThroughOdd W P n)
    {β z} (ib : Inacc W β) (hz : W.r z β)
    (high : ∀ j c, B.t.At j c → W.r (B.p j c.B.support) β)
    (i) (hi : i ≤ 2*n+1) (x : (B.t.M i).X) :
    Represented W (B.t.M i).r (B.j i) β x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact rootFamily (Y := B.t.M 0) Z (B.view _ hi) (B.elem _ hi) B.root hz x
    | 1 => exact rootFamily (Y := B.t.M 1) Z (B.view _ hi) (B.elem _ hi) B.duplicate hz x
    | i+2 =>
      obtain ⟨c,hc⟩ := B.active (i+1) (by omega) hi
      have H := (B.steps _ _ hc).1
      obtain ⟨f,b,sb,gb,uniq⟩ := seedEvaluation H x
      have bb : (B.t.M (i+2)).r b (B.j (i+2) β) := by
        apply (B.view _ hi).mem.mp
        rw [fixedInaccessible Z B ib high _ hi]
        exact (cardinalOfInacc ib).1.1.1 _ (high _ _ hc) _ sb
      obtain ⟨r,hr⟩ := hc
      obtain ⟨le,mp⟩ := activeMap _ hr
      obtain ⟨F,gF,k,hk,vk⟩ := ih _ (Nat.lt_succ_of_le le) (by omega) f
      obtain ⟨G,gG,fl⟩ := flattenFamily Z ib gF
      have eq (a) : c.map (B.j (B.t.parent (i+1)) a) = B.j (i+2) a := by
        rw [← mp]
        exact B.coherent _ r a
      have mk := (memMap c _ _).mp hk
      rw [eq] at mk
      let v := ![B.j (B.t.parent (i+1)) F,k,f]
      have mv : graphValue (B.t.M (i+2)).r (c.map (B.j (B.t.parent (i+1)) F))
          (c.map k) (c.map f) :=
        (evalReal _ (0 : Fin 3) 1 2 (c.map ∘ v)).mp
          ((FiniteClosure.activeElementary c (Core.eval (0 : Fin 3) 1 2) v).mp
            ((evalReal _ (0 : Fin 3) 1 2 v).mpr vk))
      rw [eq] at mv
      exact ⟨G,gG,flattenAt (Y := B.t.M (i+2)) Z (B.elem _ hi) fl _ _ _ _ mk bb mv gb uniq⟩

open D01_09c3

/-- A column of a common archive, restricted to a specified height. -/
def Column (W : World M) (p H i κ h : M) :=
  ∀ x, W.r x κ → ∀ z, Index W p i x z → (W.r x h ↔ W.r z H)

private theorem columnFormula {α : Type} (p H i κ h : α) :
    Uniform.U.{u} (fun W t => Column W (t p) (t H) (t i) (t κ) (t h)) := by
  unfold Column
  repeat' first | refine uniformIndex _ _ _ _ | apply Uniform.mem |
    apply Uniform.U.all | apply Uniform.U.imp | apply Uniform.U.iff

private theorem fixedIndex (Z : SetTheory.models W.r Core.ZFC)
    {E : Over W} {N : Set M} {j : M → N} (img : ∀ x, Image W E x (j x).val)
    {i} (hi : W.r i E.B.κ) : (j i).val = i := by
  have ze : SetTheory.models E.B.r Core.ZFC := E.ambient.symm ▸ Z
  obtain ⟨P,k,c,hk⟩ := realizes.{u,0} (baseOf E) ze E.E (fun _ => 0)
  exact ((imageIff (E := E) Z hk _ _).mp (img i)).trans
    (hk.crit.2.2 i (by rw [E.ambient]; exact hi))

set_option maxHeartbeats 1200000 in
/-- Agreement on one combined archive projects to each column whose
index is below the critical point. -/
theorem columnTrace (Z : SetTheory.models W.r Core.ZFC)
    {N : Set M} {j : M → N} (C : Core.classEmbedding W.r N j)
    {p H i κ δ θ K L h : M}
    (T : Table W p δ) (kd : W.r κ δ) (it : Inacc W θ) (td : W.r θ δ)
    (ik : W.r i κ) (kt : W.r κ θ) (fix : (j i).val = i)
    (le : θ = (j κ).val ∨ W.r θ (j κ).val)
    (trace : ∀ z, W.r z θ → (W.r z (j K).val ↔ W.r z H))
    (col : Column W p H i δ h) (cut : Column W p K i κ L) :
    ∀ x, W.r x θ → (W.r x (j L).val ↔ W.r x h) := by
  let : Nonempty N := ⟨j i⟩
  have Z' := target Z C
  obtain ⟨U,ur⟩ := worldOf (r := fun a b : N => W.r a.val b.val)
    (fun _ h => Z' _ (.inr h))
  have Y : SetTheory.models U.r Core.ZFC := ur.symm ▸ Z'
  let v : N ↪ M := ⟨Subtype.val,Subtype.val_injective⟩
  have J : Inclusion U W v := by
    refine ⟨fun _ h => Y _ (.inr h),fun _ h => Z _ (.inr h),?_⟩
    intro a z
    rw [ur]
    exact ⟨fun h => ⟨⟨z,C.1 h a.property⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩; exact h⟩
  have data : Table U (j p) (j δ) ∧ Column U (j p) (j K) (j i) (j κ) (j L) := by
    obtain ⟨φ,hφ⟩ := (uTable.{u} (0 : Fin 6) 1).and (columnFormula 0 2 3 4 5)
    let env := ![p,δ,K,i,κ,L]
    apply (hφ U Y (j ∘ env)).mp
    rw [ur]
    exact (C.2.2 φ env).mp ((hφ W Z env).mpr ⟨T,cut⟩)
  obtain ⟨Q,read⟩ := data
  have od := (ordinalRealize W.r (fun _ => δ) ()).2.1.mp T.choose.ord
  have ot := ordMember od td
  have jd := (ordinalRealize U.r (fun _ => j δ) ()).2.1.mp Q.choose.ord
  have jk : U.r (j κ) (j δ) := by
    rw [ur]
    exact (C.2.2 (Core.mem (0 : Fin 2) 1) ![κ,δ]).mp kd
  have tn : θ ∈ N := le.elim (fun e => e.symm ▸ (j κ).property) (fun l => C.1 l (j κ).property)
  let t : N := ⟨θ,tn⟩
  have tl : t = j κ ∨ U.r t (j κ) := le.imp (fun e => Subtype.ext e) (J.mem _ _).mp
  have tj : U.r t (j δ) := tl.elim (fun e => e.symm ▸ jk) (jd.1 _ jk _)
  have ji : U.r (j i) t := (J.mem _ _).mp (show W.r (j i).val θ from fix.symm ▸ ot.1 _ kt _ ik)
  intro x xt
  let b : N := ⟨x,C.1 xt tn⟩
  have bt : U.r b t := (J.mem _ _).mp xt
  have bk := tl.elim (fun e => e ▸ bt) (fun l => (ordMember jd jk).1 _ l _ bt)
  obtain ⟨z,iz,_⟩ := Q.total (jd.1 _ tj _ ji) (jd.1 _ tj _ bt)
  have ix : Index W p i x z.val := by
    have m := (J.compare (Q.localIndex (ordMember jd tj) (jd.1 _ tj))
      (T.localIndex (θ := v t) ot (od.1 _ td)) ji bt z).mp iz
    change Index W p (j i).val x z.val at m
    rwa [fix] at m
  have zt := (T.closed Z it (od.1 _ td) _ _ _ ix).mpr ⟨ot.1 _ kt _ ik,xt⟩
  exact (J.mem b (j L)).trans ((read b bk z iz).trans
    ((J.mem z (j K)).symm.trans ((trace _ zt).trans (col x (od.1 _ td _ xt) _ ix).symm)))

/-- Each archive can use its own extender. This formulation has a
first-order definition and so can be transferred to an iterate. -/
def Traced (W : World M) (δ κ H : M) :=
  ∀ θ, Inacc W θ → W.r κ θ → W.r θ δ →
    ∃ L k t, (∀ x, W.r x L ↔ W.r x H ∧ W.r x κ) ∧
      Uniform.Move W δ κ θ L k t ∧ W.r θ k ∧
      ∀ x, W.r x θ → (W.r x t ↔ W.r x H)

private theorem tracedFormula {α : Type} (δ κ H : α) :
    Uniform.U.{u} (fun W v => Traced W (v δ) (v κ) (v H)) := by
  unfold Traced
  repeat' first | refine Uniform.movesDef _ _ _ _ _ _ | apply Uniform.inaccessible |
    apply Uniform.mem | apply Uniform.U.and | apply Uniform.U.iff |
    apply Uniform.U.imp | apply Uniform.U.all | apply Uniform.U.ex

theorem traceOfColumn (Z : SetTheory.models W.r Core.ZFC)
    {δ p H κ i h} (wd : Woodin.IsWoodin W.r δ)
    (T : Table W p δ) (s : Woodin.StrongBelow W.r δ H κ)
    (ik : W.r i κ) (col : Column W p H i δ h) (ik' : Inacc W κ) :
    Traced W δ κ h := by
  intro θ _ kt td
  have F : modelsZF W.r := fun σ h => Z σ (.inr h)
  have od := wd.1.1
  have kd := s.2.2.1
  obtain ⟨id,cof⟩ := WoodinSize.size W.r Z δ wd
  obtain ⟨a,ta,ad,ma⟩ := cof _ td
  have ia : Inacc W a := Measure.stronglyInaccessible _ Z _ ma
  have oa := ordMember od ad
  have ka := oa.1 _ ta _ kt
  obtain ⟨E,ek,ea,str,N,j,C,img,le,K,cut,tr⟩ := codedMove Z s ka ad ia
  obtain ⟨L,hl⟩ := cutSet F h (P := fun x => W.r x κ) (memC W.r () κ)
  have cutCol : Column W p K i κ L := by
    intro x xk z iz
    have zk := (T.closed Z ik' (od.1 _ kd) _ _ _ iz).mpr ⟨ik,xk⟩
    rw [hl,cut,col x (od.1 _ kd _ xk) z iz]
    simp only [xk,zk]
  have fix := fixedIndex Z img (show W.r i E.B.κ by rwa [ek])
  have trace := columnTrace Z C T kd ia ad ik ka fix le tr col cutCol
  have jk : isOrdSet W.r (j κ).val := by
    rw [← E.ambient] at C F od kd ⊢
    exact imageOrd (B := E.B) F C (ordMember od kd)
  refine ⟨L,_,_,hl,⟨E,small Z id E (ea.symm ▸ ad),ek,ea.symm ▸ ta,
    ea.symm ▸ ia,ea.symm ▸ str,img κ,img L⟩,?_,fun x hx => trace x (oa.1 _ ta _ hx)⟩
  exact le.elim (fun h => h ▸ ta) (fun l => jk.1 _ l _ ta)

/-- Restrict to high bits so the combined code itself forces its
strong point above the requested bound. A marker at a fresh index
ensures nonemptiness even if every input set is empty. -/
theorem combineArchives (Z : SetTheory.models W.r Core.ZFC)
    {δ β f} (wd : Woodin.IsWoodin W.r δ) (bd : W.r β δ) (gf : graphOn W.r f β) :
    ∃ κ, W.r β κ ∧ W.r κ δ ∧ Inacc W κ ∧
      ∀ i h, W.r i β → graphValue W.r f i h →
        (∀ x, W.r x h → W.r β x) → Traced W δ κ h := by
  have F : modelsZF W.r := fun σ h => Z σ (.inr h)
  have od := wd.1.1
  obtain ⟨id,cof⟩ := WoodinSize.size W.r Z δ wd
  obtain ⟨a,ba,ad,_⟩ := cof _ bd
  obtain ⟨ini,inf⟩ := cardinalOfInacc (W := W) id
  obtain ⟨p,T,dom,_⟩ := indexing W Z δ ini inf
  let tag := fun z => ∃ i x, W.r β x ∧ Index W p i x z ∧
    (i = β ∨ ∃ h, graphValue W.r f i h ∧ W.r x h)
  have dt : Reflection.D W.r (fun v : Unit → M => tag (v ())) := by
    have d : Reflection.D W.r (fun v : Fin 2 → M => ∃ i x, W.r (v 0) x ∧
        Index W p i x (v 1) ∧ (i = v 0 ∨ ∃ h, graphValue W.r f i h ∧ W.r x h)) := by
      repeat' first | refine dIndex F _ _ _ _ | apply graphC | apply deq |
        apply Reflection.D.mem | apply dor | apply Reflection.D.and | apply Reflection.D.ex
    exact d.sub ![.inr β,.inl ()]
  obtain ⟨H,hh⟩ := cutSet F δ (P := tag) dt
  have ne : ∃ z, W.r z H := by
    obtain ⟨z,iz,zd⟩ := T.total bd ad
    exact ⟨z,(hh _).mpr ⟨zd,β,a,ba,iz,.inl rfl⟩⟩
  have high (z) (hz : W.r z H) : W.r β z := by
    obtain ⟨zd,i,x,bx,iz,_⟩ := (hh _).mp hz
    exact (dom _ _ _ iz).2.elim (fun l => (ordMember od zd).1 _ l _ bx) (fun e => e ▸ bx)
  obtain ⟨κ,bk,ik,s⟩ := strongAbove Z wd (fun z hz => ((hh z).mp hz).1) ne high
  refine ⟨κ,bk,s.2.2.1,ik,?_⟩
  intro i h ib gh above
  apply traceOfColumn Z wd T s ((ordMember od s.2.2.1).1 _ bk _ ib) _ ik
  intro x xd z iz
  rw [hh]
  constructor
  · intro xh
    obtain ⟨w,iw,wd'⟩ := T.total (od.1 _ bd _ ib) xd
    exact ⟨T.unique iw iz ▸ wd',i,x,above x xh,iz,.inr ⟨h,gh,xh⟩⟩
  rintro ⟨_,j,y,_,jy,hj⟩
  obtain ⟨rfl,rfl⟩ := T.inj iz jy
  rcases hj with eq | ⟨u,gu,xu⟩
  · exact (noSelf F _ (eq ▸ ib)).elim
  obtain rfl := (gf.1.2 i ib).unique gh gu
  exact xu

private theorem traceFamilyFormula {α : Type} (β f δ κ : α) :
    Uniform.U.{u} (fun W v => ∀ i h, W.r i (v β) → graphValue W.r (v f) i h →
      (∀ x, W.r x h → W.r (v β) x) → Traced W (v δ) (v κ) h) := by
  repeat' first | refine tracedFormula _ _ _ | apply Uniform.mem | apply Uniform.gv |
    apply Uniform.U.imp | apply Uniform.U.all

/-- A bound in the odd model can first be raised to a fixed root
inaccessible. The index of the representing family is then below it. -/
theorem fixedBound (h : assumptions W P A) (B : ThroughOdd W P n)
    {a} (ha : a ≤ 2*n+1) {b} (bd : (B.t.M a).r b (B.j a P.δ)) :
    ∃ β, W.r β P.δ ∧ Inacc W β ∧ (B.t.M a).r b (B.j a β) ∧
      ∀ i c, B.t.At i c → W.r (B.p i c.B.support) β := by
  have low : W.r (B.p a b) P.δ := by
    rw [← B.delta a ha]
    exact (B.view a ha).mem.mpr bd
  obtain ⟨d,dd,ld,high⟩ := supportBound h B low
  obtain ⟨β,db,bd',mb⟩ := (WoodinSize.size W.r (zfc h) P.δ h.1).2 _ dd
  have ib : Inacc W β := Measure.stronglyInaccessible W.r (zfc h) β mb
  have tr := (ordMember h.1.1.1 bd').1 _ db
  have above := fun i c hc => tr _ (high i c hc)
  refine ⟨β,bd',ib,?_,above⟩
  apply (B.view a ha).mem.mp
  rw [fixedInaccessible (zfc h) B ib above _ ha]
  exact tr _ ld

/-- The archive itself need not be in the pointwise range of j. -/
theorem traceAtStage (h : assumptions W P A) (B : ThroughOdd W P n)
    {a} (ha : a ≤ 2*n+1) {V : World (B.t.M a).X} (ev : V.r = (B.t.M a).r)
    {β} (bd : W.r β P.δ) (ib : Inacc W β)
    (high : ∀ i c, B.t.At i c → W.r (B.p i c.B.support) β)
    {H} (above : ∀ x, V.r x H → V.r (B.j a β) x) :
    ∃ τ, V.r (B.j a β) τ ∧ V.r τ (B.j a P.δ) ∧ Inacc V τ ∧ Inacc W (B.p a τ) ∧
      Traced V (B.j a P.δ) τ H := by
  have Z := zfc h
  have ZV : SetTheory.models V.r Core.ZFC := by
    rw [ev]
    exact modelsAt (D := B.t.M a) Z (B.elem a ha)
  obtain ⟨_,o,lo,sub⟩ := cardinalOfInacc ib
  obtain ⟨z,hz,_⟩ := lo.1.1
  obtain ⟨f,gf,k,hk,gk⟩ := representedAt Z B ib (sub z hz) high _ ha H
  obtain ⟨κ,bk,kd,ik,all⟩ := combineArchives Z h.1 bd gf
  have tr := (ordMember h.1.1.1 kd).1 _ bk
  have fix := fixedInaccessible Z B ik (fun i c hc => tr _ (high _ _ hc)) a ha
  refine ⟨B.j a κ,?_,?_,?_,by rwa [fix],?_⟩
  · rw [ev]
    exact (B.elem a ha (Core.mem (0 : Fin 2) 1) ![β,κ]).mp bk
  · rw [ev]
    exact (B.elem a ha (Core.mem (0 : Fin 2) 1) ![κ,P.δ]).mp kd
  · obtain ⟨φ,t⟩ := Uniform.inaccessible.{u} (0 : Fin 1)
    apply (t V ZV (B.j a ∘ ![κ])).mp
    rw [ev]
    exact (B.elem a ha φ ![κ]).mp ((t W Z ![κ]).mpr ik)
  obtain ⟨φ,t⟩ := traceFamilyFormula.{u} (0 : Fin 4) 1 2 3
  let env := ![β,f,P.δ,κ]
  have jφ := (B.elem a ha φ env).mp ((t W Z env).mpr all)
  rw [← ev] at jφ hk gk
  exact (t V ZV (B.j a ∘ env)).mp jφ k H hk gk above

variable {δ η m x β : M} {R : M → TypeRecords.Stage M}

/-- Archive construction local to the iterate. Here only inaccessibility
of δ is needed. The strong point will be supplied from outside. -/
theorem localArchive (Z : SetTheory.models W.r Core.ZFC)
    (id : Inacc W δ) (o : IsOrdinal W.r η) (de : W.r δ η)
    (tuple : Internal.Tuple W η m x) (R : M → TypeRecords.Stage M) (β : M) :
    ∃ p G H, Table W p δ ∧ Rows W R η δ m x β G ∧
      (∀ z, W.r z H ↔ Mark W p G β δ z) ∧ ∀ z, W.r z H → W.r β z := by
  have F : modelsZF W.r := fun σ h => Z σ (.inr h)
  obtain ⟨ini,inf⟩ := cardinalOfInacc id
  obtain ⟨p,T,dom,_⟩ := indexing W Z _ ini inf
  obtain ⟨d,hd⟩ := cutSet F δ (P := fun i => W.r β i ∧ Inacc W i)
    (((Reflection.D.mem W.r true false).sub (fun b => if b then .inr β else .inl ())).and
      (dInacc (W := W) ()))
  have level (i) (hi : W.r i d) : Domain W i ∧ W.r i η ∧ W.r m i := by
    obtain ⟨lt,_,ii⟩ := (hd i).mp hi
    obtain ⟨di,mi⟩ := inaccDomain F ii tuple.1
    exact ⟨di,((ordinalRealize W.r (fun _ => η) ()).2.1.mp o).1 _ de _ lt,mi⟩
  have dp : Def₂ W.r (Payload W R η δ m x) := by
    intro α i y
    exact (dPayload Z R η δ m x).sub (fun b => .inl (if b then i else y))
  have total (i) (hi : W.r i d) : ∃ y, Payload W R η δ m x i y := by
    obtain ⟨di,ie,_⟩ := level i hi
    obtain ⟨e,he⟩ := enumerate Z ((hd i).mp hi).2.2
    obtain ⟨b,hb⟩ := types W Z R η δ m x i o di ie (ordinalInV F o de) tuple
    exact ⟨_,e,b,rfl,he,Set.ext_iff.mp hb.2.2.2.2⟩
  obtain ⟨G,gG,val⟩ := Factor.Tree.select F (Z _ (.inl rfl)) d _ dp total
  have rows : Rows W R η δ m x β G := by
    refine ⟨d,fun i => (hd i).trans (by tauto),gG,?_⟩
    intro i hi
    obtain ⟨y,hy⟩ := (gG.1.1 i).mp hi
    obtain ⟨e,b,rfl,en,body⟩ := val i y hy
    obtain ⟨di,ie,mi⟩ := level i hi
    exact ⟨e,b,hy,en,⟨di,ie,ordinalInV F o de,tuple,Set.ext body⟩,mi⟩
  have dm : Reflection.D W.r (fun v : Fin 3 → M => Mark W p G (v 0) (v 1) (v 2)) := by
    unfold Mark Cell TypeArchive.Edge Triple
    repeat' first | refine dRelevant Z _ _ _ | refine dIndex F _ _ _ _ |
      refine dRow F _ _ _ _ _ | refine dInacc (W := W) _ | refine graphD _ _ _ _ |
      refine deq _ _ _ | apply Reflection.D.mem | apply dor |
      apply Reflection.D.ex | apply Reflection.D.and
  obtain ⟨H,hH⟩ := cutSet F δ (P := Mark W p G β δ) (dm.sub ![.inr β,.inr δ,.inl ()])
  refine ⟨p,G,H,T,rows,?_,?_⟩
  · intro z
    rw [hH]
    apply and_iff_right_of_imp
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,iz⟩
    obtain ⟨hi,hj,_⟩ := (T.choose_spec _ _ _).mp iz
    obtain ⟨w,iw,wd⟩ := T.total hi hj
    exact T.unique iw iz ▸ wd
  intro z hz
  obtain ⟨zd,a,_,_,_,_,_,ba,_,_,_,_,_,_,iz⟩ := (hH _).mp hz
  exact (dom _ _ _ iz).1.elim (fun az => (ordMember ini.1 zd).1 _ az _ ba) (fun eq => eq ▸ ba)

theorem movesOfTrace (Z : SetTheory.models W.r Core.ZFC)
    (id : Inacc W δ) (o : IsOrdinal W.r η) (de : W.r δ η)
    (tuple : Internal.Tuple W η m x)
    (cof : ∀ z, W.r z δ → ∃ y, W.r z y ∧ W.r y δ ∧ Inacc W y)
    {p G H κ} (T : Table W p δ) (rows : Rows W R η δ m x β G)
    (hH : ∀ z, W.r z H ↔ Mark W p G β δ z)
    (bk : W.r β κ) (kd : W.r κ δ) (ik : Inacc W κ) (tr : Traced W δ κ H) :
    Moves W R δ η κ m x := by
  have F : modelsZF W.r := fun σ h => Z σ (.inr h)
  have od := (cardinalOfInacc id).1.1
  have oe := (ordinalRealize W.r (fun _ => η) ()).2.1.mp o
  obtain ⟨b,rb⟩ := types W Z R η δ m x κ o (inaccDomain F ik tuple.1).1
    (oe.1 _ de _ kd) (ordinalInV F o de) tuple
  intro l hl kl ld
  obtain ⟨γ,lg,gd,ig⟩ := cof _ ld
  obtain ⟨θ,gt,td,it⟩ := cof _ gd
  have og := ordMember od gd
  have ot := ordMember od td
  have kg := og.1 _ lg _ kl
  obtain ⟨L,k,t,cut,⟨E,small,ek,ts,is,str,hk,ht⟩,tk,trace⟩ :=
    tr θ it (ot.1 _ gt _ kg) td
  have ze : SetTheory.models E.B.r Core.ZFC := E.ambient.symm ▸ Z
  obtain ⟨N,j,c,real⟩ := realizes.{u,0} (baseOf E) ze E.E (fun _ => 0)
  obtain rfl := (imageIff (E := E) Z real _ _).mp hk
  obtain rfl := (imageIff (E := E) Z real _ _).mp ht
  have C : Core.classEmbedding W.r N j := E.ambient ▸ real.emb
  have law := groundLaw F T od hH rows kd (T.closed Z ik (od.1 _ kd)) cut rb
  obtain ⟨d,hd,gg,row⟩ := rows
  have bg := og.1 _ kg _ bk
  obtain ⟨e,y,v,en,ry,_⟩ := row γ ((hd γ).mpr ⟨bg,gd,ig⟩)
  have mat := matrix F T od hH gg bg gd ig v en ry.1
  obtain ⟨u,read⟩ := transfer Z C kd T law it (od.1 _ td) (.inr tk) trace gt mat.mark
  have jk : isOrdSet W.r (j κ).val := by
    rw [← E.ambient] at C F od kd ⊢
    exact imageOrd (B := E.B) F C (ordMember od kd)
  have lt := ot.1 _ gt _ lg
  have lj := jk.1 _ tk _ lt
  have os : isOrdSet W.r E.B.support := (cardinalOfInacc is).1.1
  refine ⟨E,small,ek,os.1 _ ts _ lt,is,str,b,rb,ek.symm,kl,hl,_,_,hk,
    (imageIff (E := E) Z real b _).mpr rfl,.inl lj,?_⟩
  exact project F ry hl lg lj (compareRead F mat en read)

def ManyInacc (W : World M) (δ : M) :=
  Inacc W δ ∧ ∀ z, W.r z δ → ∃ y, W.r z y ∧ W.r y δ ∧ Inacc W y

theorem manyAt (h : assumptions W P A) (B : ThroughOdd W P n)
    {a} (ha : a ≤ 2*n+1) {V : World (B.t.M a).X} (ev : V.r = (B.t.M a).r) :
    ManyInacc V (B.j a P.δ) := by
  have ZV : SetTheory.models V.r Core.ZFC := by
    rw [ev]
    exact modelsAt (D := B.t.M a) (zfc h) (B.elem a ha)
  have u : Uniform.U.{u} (fun U (v : Fin 1 → _) => ManyInacc U (v 0)) := by
    unfold ManyInacc
    repeat' first | apply Uniform.inaccessible | apply Uniform.mem |
      apply Uniform.U.and | apply Uniform.U.imp | apply Uniform.U.all | apply Uniform.U.ex
  obtain ⟨φ,t⟩ := u
  apply (t V ZV (B.j a ∘ ![P.δ])).mp
  rw [ev]
  apply (B.elem a ha φ ![P.δ]).mp
  apply (t W (zfc h) _).mpr
  obtain ⟨id,cof⟩ := WoodinSize.size W.r (zfc h) P.δ h.1
  refine ⟨id,?_⟩
  intro z zd
  obtain ⟨y,zy,yd,my⟩ := cof z zd
  exact ⟨y,zy,yd,Measure.stronglyInaccessible _ (zfc h) _ my⟩

/-- The variant of c3 for the actual iterate, with the same response
domain inaccessible both locally and at the root. -/
theorem stageElastic (h : assumptions W P A) (B : ThroughOdd W P n)
    {a} (ha : a ≤ 2*n+1) {V : World (B.t.M a).X} (ev : V.r = (B.t.M a).r)
    {G : (B.t.M a).X → TypeRecords.Stage (B.t.M a).X} (hier : Hierarchy V G)
    {η} (o : IsOrdinal V.r η) (de : V.r (B.j a P.δ) η)
    {l : ℕ} (v : Fin l → (B.t.M a).X) (hv : ∀ i, inV V (v i) η)
    {b} (bd : V.r b (B.j a P.δ)) :
    ∃ τ, V.r b τ ∧ V.r τ (B.j a P.δ) ∧ Inacc V τ ∧ Inacc W (B.p a τ) ∧
      ∃ s d, Internal.Succ V η s ∧ TypeRecords.Realizes V G s (B.j a P.δ) v ⟨τ,d⟩ ∧
        TypeRecords.Elastic V (⟨τ,d⟩ : Fields _ l) := by
  have ZV : SetTheory.models V.r Core.ZFC := by
    rw [ev]
    exact modelsAt (D := B.t.M a) (zfc h) (B.elem a ha)
  have tu := tupleCode (W := V) (fun σ e => ZV σ (.inr e)) hv
  obtain ⟨β,low,ib,bb,high⟩ := fixedBound h B ha (ev ▸ bd : (B.t.M a).r b (B.j a P.δ))
  obtain ⟨id,cof⟩ := manyAt h B ha ev
  obtain ⟨p,g,H,T,rows,marksH,above⟩ := localArchive ZV id o de tu G (B.j a β)
  obtain ⟨τ,bt,td,it,iw,tr⟩ := traceAtStage h B ha ev low ib high above
  have move := movesOfTrace ZV id o de tu cof T rows marksH bt td it tr
  exact ⟨τ,(cardinalOfInacc it).1.1.1 _ bt _ (ev.symm ▸ bb),td,it,iw,
    D01_09c3.finish ZV hier id o de hv it td move⟩

private theorem internalElastic (F : modelsZF W.r) {l : ℕ} {τ d}
    (el : TypeRecords.Elastic W (⟨τ,d⟩ : Fields M l)) :
    Internal.Elastic W (W.num l) d := by
  let labels := fun i : Fin l => W.pair (W.num 0) (W.num i.val)
  refine ⟨numNat F _,vectorCode W l labels,⟨vectorVec F labels,?_⟩,el⟩
  intro i hi
  obtain ⟨k,rfl⟩ := numIndex hi
  exact vectorGet F labels k

open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

/-- Apply the strengthened domain choice to the very same entries
as the odd realization. The last slot is unchanged. -/
theorem elasticResponse (h : assumptions W P A) (B : ThroughOdd W P n)
    {a} (ha : a ≤ 2*n+1) {V : World (B.t.M a).X} (ev : V.r = (B.t.M a).r)
    {G : {C // Hierarchy V C}} {k : ℕ} {s t L L₁ g K b}
    (ls : Internal.Succ V L L₁) (ol : IsOrdinal V.r L)
    (req : realized V (image P (B.j a)) G s t (V.num k) L L₁ g K b)
    (kd : V.r K (B.j a P.δ)) :
    ∃ τ d η, twoBelow V η L ∧ aboveOmega V K τ ∧ V.r τ (B.j a P.δ) ∧
      Inacc V τ ∧ Inacc W (B.p a τ) ∧ Internal.Elastic V (V.num (k+2)) d ∧
      realized V (image P (B.j a)) G s t (V.num k) L η g τ d := by
  have F : modelsZF V.r := by
    rw [ev]
    exact fun σ u => modelsAt (D := B.t.M a) (zfc h) (B.elem a ha) σ (.inr u)
  obtain ⟨sec,l,m,x,sl,sm,ent,r⟩ := req
  obtain rfl := succEq F sl (V.succ k)
  obtain rfl := succEq F sm (V.succ (k+1))
  obtain ⟨v,rfl⟩ := vecRead F r.2.2.2.1.2.1
  have dl : inV V (B.j a P.δ) L₁ := r.2.2.1
  obtain ⟨id,cof⟩ := manyAt h B ha ev
  obtain ⟨c,kc,cd,ic⟩ := cof K kd
  have od := (ordinalRealize V.r (fun _ => B.j a P.δ) ()).2.1.mpr (cardinalOfInacc id).1.1
  obtain ⟨L₂,o₂,s₂⟩ := HierarchyProof.successorOrd F (ord dl.1)
  have ol₂ := (ordinalRealize V.r (fun _ => L₂) ()).2.1.mpr o₂
  have ll := (s₂ L₁).mpr (.inr rfl)
  have hv (i : Fin (k+2)) : inV V (v i) L₂ := by
    obtain ⟨y,hy,vy⟩ := r.2.2.2.1.2.2 _ (numMem V i.isLt)
    obtain rfl := getRead F v i hy
    exact inVMono F ol₂ ll vy
  obtain ⟨τ,ct,td,it,iw,η,d,se,re,el⟩ :=
    stageElastic h B ha ev G.property ol₂ (o₂.1 _ ll _ (ordLt F od dl)) v hv cd
  exact ⟨τ,d,η,⟨ol,L₁,L₂,ls,s₂,se⟩,⟨c,(inaccDomain F ic (numNat F 0)).1,kc,ct⟩,
    td,it,iw,internalElastic F el,sec,_,_,_,sl,sm,ent,re⟩


/-- Joint choice through the high realization. All the new record's
fields come from elasticResponse, including both inaccessibilities. -/
theorem jointRealization (odd : TwoLinesOddExtension.expected.{u})
    (step : EvenRound.stepExpected.{u}) :
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ (s : List (Letter W P)) (d : Diagram W P T R s) (_hD : PrefixAgreement.Rounds W d.D.t d.D.p) (m h : ℕ) (z t v : M),
    Prepared d L m h z t v →
    ∃ B U V G q κ b K b' g u, OddExtension d L L₁ Γ m h z t B U V G q κ b K b' g u ∧
    let n := s.length
    let k := h+1
    let i := 2*n
    let a := i+1
    let J := B.j a
    ∃ r r' τ d η, flat U (U.num (k+2)) κ b (U.num (k+1)) r ∧
      B.p i r = B.p a r' ∧ Internal.Elastic V (V.num (k+1)) r' ∧
      twoBelow V η (J L) ∧ aboveOmega V K τ ∧ V.r τ (J P.δ) ∧ Inacc V τ ∧ Inacc W (B.p a τ) ∧
      Internal.Elastic V (V.num (k+2)) d ∧
      realized V (image P J) G (J z) (J t) (V.num k) (J L) η g τ d := by
  intro M _ W P H dh A h T L L₁ R Γ lt ind con s d hD m h' z t v prep
  obtain ⟨B,U,V,G,q,κ,b,K,b',g,u,ext,r,r',τ₀,d₀,η₀,fl,pr,er,_,above,td,_⟩ :=
    localRound odd step W P H dh A h T L L₁ R Γ lt ind con s d hD m h' z t v prep
  refine ⟨B,U,V,G,q,κ,b,K,b',g,u,ext,?_⟩
  obtain ⟨_,_,_,_,_,_,_,ev,_,_,_,_,_,_,_,_,_,_,real⟩ := ext
  let a := 2*s.length+1
  have ZV : SetTheory.models V.r Core.ZFC := by
    rw [ev]
    exact modelsAt (D := B.t.M a) (zfc h) (B.elem a le_rfl)
  have form : Uniform.U.{u} (fun W (e : Fin 2 → _) =>
      IsOrdinal W.r (e 0) ∧ Internal.Succ W (e 0) (e 1)) := by
    unfold Internal.Succ
    repeat' first | apply Uniform.ord | apply Uniform.mem | apply Uniform.eq |
      apply Uniform.U.and | apply Uniform.U.all | apply Uniform.U.iff | apply Uniform.U.or
  have ol : IsOrdinal V.r (B.j a L) ∧ Internal.Succ V (B.j a L) (B.j a L₁) := by
    obtain ⟨φ,hφ⟩ := form
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,dom,_,_,_,_,_,_,ls,_⟩ := ind
    apply (hφ V ZV (B.j a ∘ ![L,L₁])).mp
    rw [ev]
    exact (B.elem a le_rfl φ ![L,L₁]).mp ((hφ W (zfc h) _).mpr ⟨dom.1,ls⟩)
  have od := (cardinalOfInacc (manyAt h B (a := a) le_rfl ev).1).1.1
  obtain ⟨c,_,kc,ct⟩ := above
  have kd := od.1 c (od.1 _ td _ ct) _ kc
  obtain ⟨τ,w,η,two,ab,low,iv,iw,el,re⟩ :=
    elasticResponse h B (a := a) le_rfl ev ol.2 ol.1 real kd
  exact ⟨r,r',τ,w,η,fl,pr,er,two,ab,low,iv,iw,el,re⟩

theorem entriesUnique (F : modelsZF W.r) {S L g y} {k : ℕ}
    (ex : entries W S L (W.num k) (W.num (k+1)) g x)
    (ey : entries W S L (W.num k) (W.num (k+1)) g y)
    (vx : Internal.Vec W (W.num (k+2)) x) (vy : Internal.Vec W (W.num (k+2)) y) :
    x = y := by
  apply vecExt F (numNat F _) vx vy
  intro i hi
  rcases (W.succ _ _).mp hi with hi | rfl
  · obtain ⟨⟨_ | j,lt⟩,rfl⟩ := numIndex hi
    · exact ⟨_,ex.2.1,ey.2.1⟩
    have h := numMem W (Nat.lt_of_succ_lt_succ lt)
    obtain ⟨u,v,su,_,gv,gx⟩ := ex.2.2.2 _ h
    obtain ⟨t,w,st,_,gw,gy⟩ := ey.2.2.2 _ h
    obtain rfl := (ex.1.1.2 _ h).unique gv gw
    obtain rfl := succEq F su (W.succ j)
    obtain rfl := succEq F st (W.succ j)
    exact ⟨_,gx,gy⟩
  exact ⟨_,ex.2.2.1,ey.2.2.1⟩

/-- Only the higher realization of the flat request is needed from
choose. Its original answer can be discarded, since the entries and
height at which the replacement answer is read agree exactly. -/
theorem supplyForResponse (choose : EvenRound.chooseExpected.{u})
    (supply : EvenRound.supplyExpected.{u})
    {G : {C // Hierarchy W C}} {k : ℕ} {s t L L₁ g K b r τ d η}
    (h : assumptions W P A) (ind : indiscernibles W P G L L₁)
    (req : realized W P G s t (W.num k) L L₁ g K b)
    (fl : flat W (W.num (k+2)) K b (W.num (k+1)) r)
    (er : Internal.Elastic W (W.num (k+1)) r)
    (two : twoBelow W η L) (ab : aboveOmega W K τ) (td : W.r τ P.δ)
    (re : realized W P G s t (W.num k) L η g τ d) (bd : W.r β P.δ) :
    Exceeds W G P.δ (D01_09c5.keep (k+1)) ⟨τ,d⟩ ⟨K,r⟩ ∧
    ∃ l, D01_09c4.PlusOmega W τ l ∧ ∃ e : Over W,
      inV W e.E.graph P.δ ∧ e.B.κ = K ∧ W.r β e.B.support ∧ W.r l e.B.support ∧
      Inacc W e.B.support ∧ ExactStrength W e e.B.support ∧
      ∃ y, D01_09c4.Changed.{u,u} W e ⟨K,r⟩ (D01_09c5.keep (k+1)) ⟨τ,d⟩ y := by
  have F := zf h
  obtain ⟨c,_,kc,ct⟩ := ab
  have kt := (ordMember h.1.1.1 td).1 _ ct _ kc
  obtain ⟨_,_,η',two',_,_,_,_,x,ex,rx,p,ip,_,J,J₁,y,dj,sj,lt,ry,mt⟩ :=
    choose W P G A h L L₁ ind _ _ _ _ _ _ _ _ _ req (W.succ k) fl (h.1.1.1.1 _ td _ kt)
  obtain ⟨_,i,j,s₁,s₂,s₃⟩ := two
  obtain ⟨_,i',j',s₁',s₂',s₃'⟩ := two'
  obtain rfl := succEq F s₁ s₁'
  obtain rfl := succEq F s₂ s₂'
  obtain rfl := succEq F s₃ s₃'
  obtain ⟨_,l,n,z,sl,sn,ez,rz⟩ := re
  obtain rfl := succEq F sl (W.succ k)
  obtain rfl := succEq F sn (W.succ (k+1))
  obtain rfl := entriesUnique F ex ez rx.2.2.2.1.2.1 rz.2.2.2.1.2.1
  have ej : W.r η J := by
    rcases (sj _).mp lt with lt | eq
    · exact lt
    subst J
    obtain ⟨u,ju,uj⟩ := dj.2.2 j ((s₃ j).mpr (.inr rfl))
    rcases (s₃ u).mp uj with uj|rfl
    · exact (noSelf F _ ((ordMember (ord dj.1) ((s₃ _).mpr (.inr rfl))).1 _ uj _ ju)).elim
    exact (noSelf F _ ju).elim
  have cmp : Internal.Exceeds W G P.δ (W.num (k+1)) (W.num (k+2)) p τ d K r :=
    ⟨kt,ip.1,J₁,η,J,y,x,ej,(sj _).mpr (.inr rfl),ry,rz,mt⟩
  obtain ⟨rfl,out⟩ := supply W (zfc h) G (k+1) _ _ _ _ _ _ _ ip er cmp td bd
  exact ⟨cmp,out⟩

end Families

open D01_09c2 TypeArchive

section Comparison
variable {A B : {F // Hierarchy W F}}

private theorem agreeAtoms {η : M}
    (lo : ∀ i j p c δ x, Internal.L W (A.val η) i j p c δ x ↔
      Internal.L W (B.val η) i j p c δ x)
    (el : ∀ i δ κ x, Internal.D W (A.val η) i δ κ x ↔
      Internal.D W (B.val η) i δ κ x)
    {R : M → M → Prop} {f b : M} (h : Internal.atom W R f b) :
    Internal.holds W (A.val η) b ↔ Internal.holds W (B.val η) b := by
  unfold Internal.holds
  apply or_congr Iff.rfl
  unfold Internal.L at lo
  unfold Internal.D at el
  rcases h with ⟨_,rfl⟩ | ⟨t,_,_,y,z,ht,_,_,_,rfl⟩ |
    ⟨i,j,p,_,_,_,y,z,u,_,_,_,_,_,rfl⟩ | ⟨i,_,_,_,y,z,u,_,_,_,_,_,rfl⟩
  · simp [Ne.symm (pair_ne_zero W _ _)]
  · rcases ht with rfl|rfl|rfl <;> simp [pairEq,numEq]
  · simpa [pairEq,numEq] using lo i j p y z u
  · simpa [pairEq,numEq] using el i y z u

private theorem agreeTests {η : M} (o : IsOrdinal W.r η)
    (ih : ∀ ν, W.r ν η → ∀ n κ δ x, Internal.completeType W A.val ν n κ δ x =
      Internal.completeType W B.val ν n κ δ x) (n κ δ x c : M) :
    Internal.truth W (A.val η) η n κ δ x c ↔ Internal.truth W (B.val η) η n κ δ x c := by
  have lo (i j p a d t) : Internal.L W (A.val η) i j p a d t ↔
      Internal.L W (B.val η) i j p a d t := by
    rw [(A.property η o).1,(B.property η o).1]
    unfold Internal.LowerClause Internal.Realizes
    iterate 5 (apply and_congr_right; intro)
    iterate 4 (apply exists_congr; intro)
    apply and_congr_right
    intro h
    simp only [ih _ h]
  have el (i d k t) : Internal.D W (A.val η) i d k t ↔
      Internal.D W (B.val η) i d k t := by
    rw [(A.property η o).2,(B.property η o).2]
    unfold Internal.ElasticClause Internal.Realizes
    iterate 6 (apply and_congr_right; intro)
    apply exists_congr
    intro ζ
    apply and_congr_right
    intro hs
    simp only [ih ζ ((hs ζ).mpr (.inr rfl))]
  have eq (R : M → M → Prop) (f z : M) :
      (∃ b, Internal.atom W R f b ∧ ((z = W.num 1 ∧ Internal.holds W (A.val η) b) ∨
        (z = W.num 0 ∧ ¬ Internal.holds W (A.val η) b))) ↔
      (∃ b, Internal.atom W R f b ∧ ((z = W.num 1 ∧ Internal.holds W (B.val η) b) ∨
        (z = W.num 0 ∧ ¬ Internal.holds W (B.val η) b))) := by
    apply exists_congr
    intro b
    apply and_congr_right
    intro hb
    rw [agreeAtoms lo el hb]
  unfold Internal.truth
  dsimp only
  simp_rw [eq]

private theorem definableTruth (Z : SetTheory.models W.r Core.ZFC) (a : Defined W A)
    {α : Type} (i n k d x c : α) :
    Reflection.D W.r (fun s => IsOrdinal W.r (s i) ∧
      Internal.truth W (A.val (s i)) (s i) (s n) (s k) (s d) (s x) (s c)) := by
  obtain ⟨φ,hφ⟩ := a
  obtain ⟨q,hq⟩ := Uniform.truth.{u} (0 : Fin 8) 1 2 3 4 5 6 7
  have e : Reflection.D W.r (fun s : α → M => IsOrdinal W.r (s i) ∧ ∃ l r,
      Core.satisfies W.r φ ![s i,l,r] ∧
      Internal.truth W ⟨l,r⟩ (s i) (s n) (s k) (s d) (s x) (s c)) := by
    apply D.and
    · exact ⟨Unit,inferInstance,Core.ordinal (),fun _ => .inl i,fun _ => Iff.rfl⟩
    apply D.ex
    apply D.ex
    apply D.and
    · exact ⟨_,inferInstance,φ,![.inl (some (some i)),.inl (some none),.inl none],fun _ => by
        apply iff_of_eq; congr 1; funext r; fin_cases r <;> rfl⟩
    · exact ⟨_,inferInstance,q,![.inl (some none),.inl none,.inl (some (some i)),
        .inl (some (some n)),.inl (some (some k)),.inl (some (some d)),
        .inl (some (some x)),.inl (some (some c))],fun _ => hq W Z _⟩
  apply e.cong
  intro s
  apply and_congr_right
  intro o
  simp only [hφ _ o]
  constructor
  · rintro ⟨l,r,⟨rfl,rfl⟩,h⟩
    exact h
  · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩

theorem completeIndependent (Z : SetTheory.models W.r Core.ZFC)
    (a : Defined W A) (b : Defined W B) {η : M} (o : IsOrdinal W.r η) (n k δ x : M) :
    Internal.completeType W A.val η n k δ x = Internal.completeType W B.val η n k δ x := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have h : ∀ y, ∀ m l d t c, (IsOrdinal W.r y ∧ Internal.truth W (A.val y) y m l d t c) ↔
      (IsOrdinal W.r y ∧ Internal.truth W (B.val y) y m l d t c) := by
    refine setInduction F ?_ ?_
    · iterate 5 apply D.all
      apply diff
      · exact definableTruth Z a _ _ _ _ _ _
      · exact definableTruth Z b _ _ _ _ _ _
    intro y ih m l d t c
    apply and_congr_right
    intro oy
    apply agreeTests oy
    intro z hz i j r s
    have oz : IsOrdinal W.r z := (ordinalRealize W.r (fun _ => z) ()).2.1.mpr (ordMember (D01_09e1.ord oy) hz)
    ext w
    exact and_congr_right fun _ => by simpa [oz] using ih z hz i j r s w
  ext c
  exact and_congr_right fun _ => by simpa [o] using h η n k δ x c

def SomeReal (W : World M) (η δ n x k b : M) :=
  letI : Nonempty M := ⟨η⟩
  ∃ C : {F // Hierarchy W F}, Defined W C ∧ Internal.Realizes W C.val η δ n x k b

theorem someReal_iff (Z : SetTheory.models W.r Core.ZFC) (a : Defined W A)
    {η δ n x k b} : SomeReal W η δ n x k b ↔ Internal.Realizes W A.val η δ n x k b := by
  refine ⟨?_,fun r => ⟨_,a,r⟩⟩
  rintro ⟨C,h,r⟩
  have e := completeIndependent Z a h r.2.2.1.1 n k δ x
  unfold Internal.Realizes
  rwa [e]

private theorem someFormula {α : Type} (η δ n x k b : α) :
    Uniform.U.{u} (fun W s => SomeReal W (s η) (s δ) (s n) (s x) (s k) (s b)) := by
  obtain ⟨φ,hφ⟩ := D01_09c2.uniform.{u}
  have d : Uniform.U.{u} (fun W (s : α → _) => letI := Nonempty.intro (s η); ∃ l r, Core.satisfies W.r φ ![s η,l,r] ∧
      Uniform.Real W l r (s η) (s δ) (s n) (s x) (s k) (s b)) := by
    apply Uniform.U.ex
    apply Uniform.U.ex
    apply Uniform.U.and
    · let v : Fin 3 → Option (Option α) := ![some (some η),some none,none]
      refine ⟨Formula.relabel v φ,?_⟩
      intro N _ V Z s
      let _ := Core.interpret V.r
      apply Formula.realize_relabel.trans
      apply iff_of_eq
      change Core.satisfies V.r φ (s ∘ v) = Core.satisfies V.r φ _
      congr 1
      funext i
      fin_cases i <;> rfl
    · exact Uniform.uReal _ _ _ _ _ _ _ _
  apply d.congr
  intro N _ V Z s
  obtain ⟨F,hF,hh⟩ := hφ V Z
  let C : {F // Hierarchy V F} := ⟨F,hF⟩
  rw [someReal_iff (A := C) Z ⟨φ,hh⟩]
  have e := @Uniform.real_iff N V F (s η) (s δ) (s n) (s x) (s k) (s b)
    (F (s η)).lower (F (s η)).elastic rfl
  constructor
  · rintro ⟨l,r,u,g⟩
    obtain ⟨rfl,rfl⟩ := (hh _ g.2.2.1.1 _ _).mp u
    exact e.mp g
  · intro g
    exact ⟨_,_,(hh _ g.2.2.1.1 _ _).mpr ⟨rfl,rfl⟩,e.mpr g⟩

def Switch (W : World M) (δ β L L₁ J₁ : M) :=
  ∀ n x, Internal.Tuple W β n x → ∀ k, Domain W k → W.r k δ →
    ∃ m p z w b, Internal.Succ W n m ∧ initialSlots W n m p ∧
      Internal.Match W n p x z ∧ Internal.Match W n p x w ∧ Internal.Get W z n L ∧
      SomeReal W L₁ δ m z k b ∧ SomeReal W J₁ δ m w k b

private theorem switchFormula {α : Type} (δ β L L₁ J₁ : α) :
    Uniform.U.{u} (fun W s => Switch W (s δ) (s β) (s L) (s L₁) (s J₁)) := by
  unfold Switch initialSlots Internal.Succ
  repeat' first | refine someFormula _ _ _ _ _ _ | refine Uniform.tupleOK _ _ _
                | refine Uniform.domain _ | refine Uniform.inj _ _ _ | refine Uniform.matching _ _ _ _
                | refine Uniform.get _ _ _ | apply Uniform.mem | apply Uniform.eq
                | apply Uniform.U.imp | apply Uniform.U.iff | apply Uniform.U.or | apply Uniform.U.and
                | apply Uniform.U.ex | apply Uniform.U.all

theorem switchAlong {N : Type u} [Nonempty N] {V : World N}
    (Z : SetTheory.models W.r Core.ZFC) (ZV : SetTheory.models V.r Core.ZFC)
    {j : M → N} (hj : SetTheory.elementary W.r V.r j) (a : Defined W A)
    {δ β L J L₁ L₃ J₁} (tops : D01_09c5.InternalTops W A δ β L J L₁ L₃ J₁) :
    Switch V (j δ) (j β) (j L) (j L₁) (j J₁) := by
  obtain ⟨φ,hφ⟩ := switchFormula.{u} (0 : Fin 5) 1 2 3 4
  let s := ![δ,β,L,L₁,J₁]
  apply (hφ V ZV (j ∘ s)).mp
  apply (hj φ s).mp
  apply (hφ W Z s).mpr
  intro n x t k dk kd
  obtain ⟨m,p,z,w,b,_,sm,ip,id,hz,hw,g,_,r,u,_⟩ := tops n x t k dk kd
  exact ⟨m,p,z,w,b,sm,⟨ip,id⟩,hz,hw,g,⟨_,a,r⟩,⟨_,a,u⟩⟩

theorem higherFlat (Z : SetTheory.models W.r Core.ZFC) (a : Defined W A)
    {k : ℕ} {s t β L L₁ J₁ g K b r}
    (sw : Switch W P.δ β L L₁ J₁) (sv : inV W P.S β)
    (req : realized W P A s t (W.num k) L L₁ g K b) (kd : W.r K P.δ)
    (fl : flat W (W.num (k+2)) K b (W.num (k+1)) r) :
    ∃ x y, entries W P.S L (W.num k) (W.num (k+1)) g x ∧
      Internal.Vec W (W.num (k+2)) x ∧
      Internal.Realizes W A.val J₁ P.δ (W.num (k+1)) y K r ∧
      Internal.Match W (W.num (k+1)) (injectionCode W (D01_09c5.keep (k+1))) y x := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨sec,l,m,x,sl,sm,ex,rx⟩ := req
  obtain rfl := succEq F sl (W.succ k)
  obtain rfl := succEq F sm (W.succ (k+1))
  have vx := rx.2.2.2.1.2.1
  obtain ⟨v,rfl⟩ := vecRead F vx
  let y := vectorCode W (k+1) (fun i => v i.castSucc)
  have vy : Internal.Vec W (W.num (k+1)) y := vectorVec F _
  have restrict (i u) (hi : W.r i (W.num (k+1)))
      (gu : Internal.Get W (vectorCode W _ v) i u) : Internal.Get W y i u := by
    obtain ⟨j,rfl⟩ := numIndex hi
    obtain rfl := getRead F v j.castSucc gu
    exact vectorGet F (fun i : Fin (k+1) => v i.castSucc) j
  have ty : Internal.Tuple W β (W.num (k+1)) y := by
    refine ⟨numNat F _,vy,?_⟩
    intro i hi
    obtain ⟨⟨_ | j,lt⟩,rfl⟩ := numIndex hi
    · exact ⟨_,restrict _ _ hi ex.2.1,sv⟩
    have h := numMem W (Nat.lt_of_succ_lt_succ lt)
    obtain ⟨u,w,su,_,gw,gx⟩ := ex.2.2.2 _ h
    obtain rfl := succEq F su (W.succ j)
    exact ⟨_,restrict _ _ hi gx,entryBound F sec sv h gw⟩
  obtain ⟨m,p,z,w,b',sm,ip,mz,mw,last,low,high⟩ := sw _ _ ty _ rx.1 kd
  obtain rfl := succEq F sm (W.succ (k+1))
  have rz := (someReal_iff Z a).mp low
  have rw' := (someReal_iff Z a).mp high
  have zx : z = vectorCode W _ v := by
    apply vecExt F (numNat F _) rz.2.2.2.1.2.1 vx
    intro i hi
    rcases (W.succ _ _).mp hi with hi|rfl
    · obtain ⟨j,u,hj,hu,gz⟩ := mz i hi
      obtain rfl := getUnique F hj (ip.2 i hi)
      obtain ⟨l,rfl⟩ := numIndex hi
      obtain rfl := getUnique F hu (vectorGet F (fun i : Fin (k+1) => v i.castSucc) l)
      exact ⟨_,gz,vectorGet F v l.castSucc⟩
    · exact ⟨_,last,ex.2.2.1⟩
  subst z
  have bodies : b' = b := setExt F fun c => Set.ext_iff.mp
    (rz.2.2.2.2.trans rx.2.2.2.2.symm) c
  subst b'
  obtain ⟨d,hd,rd⟩ := subtuple W Z _ _ _ _ _ _ _ _ _ _ rw' ip.1 vy mw
  obtain ⟨_,q,iq,hq⟩ := fl
  have pq : q = p := vecExt F (numNat F _) iq.1.2.2.1 ip.1.2.2.1
    fun i hi => ⟨i,iq.2 _ hi,ip.2 _ hi⟩
  subst q
  obtain rfl := setExt F (a := r) (b := d) fun c => Set.ext_iff.mp (hq.trans hd.symm) c
  have pk : p = injectionCode W (D01_09c5.keep (k+1)) := by
    apply vecExt F (numNat F _) ip.1.2.2.1 (vectorVec F _)
    intro i hi
    obtain ⟨l,rfl⟩ := numIndex hi
    exact ⟨_,ip.2 _ hi,vectorGet F (fun i : Fin (k+1) => W.num i.val) l⟩
  exact ⟨_,_,ex,vx,rd,pk ▸ mz⟩

private theorem switchData {N : Type u} [Nonempty N] {V : World N}
    (Z : SetTheory.models W.r Core.ZFC) (ZV : SetTheory.models V.r Core.ZFC)
    {j : M → N} (hj : SetTheory.elementary W.r V.r j) (a : Defined W A)
    {L L₁} (ind : indiscernibles W P A L L₁)
    {η} (two : twoBelow V η (j L)) :
    ∃ β J J₁, inV V (j P.S) β ∧ V.r η J ∧ V.r J J₁ ∧
      Switch V (j P.δ) β (j L) (j L₁) J₁ := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have FV : modelsZF V.r := fun _ h => ZV _ (.inr h)
  obtain ⟨β,C,J,_,L₂,L₃,J₁,ob,_,_,sc,cb,_,dj,_,_,_,_,_,s₁,s₂,s₃,sj,lt,tops⟩ := ind
  have ej : W.r L₃ J := by
    rcases (sj _).mp lt with lt | eq
    · exact lt
    subst J
    obtain ⟨u,ju,uj⟩ := dj.2.2 L₂ ((s₃ L₂).mpr (.inr rfl))
    rcases (s₃ u).mp uj with uj|rfl
    · exact (irreflSet F _ ((ordMember (ord dj.1) ((s₃ _).mpr (.inr rfl))).1 _ uj _ ju)).elim
    exact (irreflSet F _ ju).elim
  have sm {x y} (s : Internal.Succ W x y) : Internal.Succ V (j x) (j y) := by
    have h : Uniform.U.{u} (fun W (f : Fin 2 → _) => Internal.Succ W (f 0) (f 1)) := by
      unfold Internal.Succ
      repeat' first | apply Uniform.mem | apply Uniform.eq | apply Uniform.U.all |
        apply Uniform.U.iff | apply Uniform.U.or
    obtain ⟨φ,hφ⟩ := h
    exact (hφ V ZV (j ∘ ![x,y])).mp ((hj φ ![x,y]).mp ((hφ W Z _).mpr s))
  obtain ⟨_,u,v,g₁,g₂,g₃⟩ := two
  obtain rfl := succEq FV g₁ (sm s₁)
  obtain rfl := succEq FV g₂ (sm s₂)
  obtain rfl := succEq FV g₃ (sm s₃)
  refine ⟨_,j J,_,?_,(hj (Core.mem (0 : Fin 2) 1) ![L₃,J]).mp ej,
    (sm sj _).mpr (.inr rfl),switchAlong Z ZV hj a tops⟩
  obtain ⟨φ,hφ⟩ := Uniform.level.{u} (0 : Fin 2) 1
  exact (hφ V ZV (j ∘ ![P.S,β])).mp
    ((hj φ ![P.S,β]).mp ((hφ W Z _).mpr (inVMono F ob cb sc)))

theorem comparisonAlong {N : Type u} [Nonempty N] {V : World N}
    {D L L₁} (h : assumptions W P D) (a : Defined W A)
    (ind : indiscernibles W P A L L₁)
    (ZV : SetTheory.models V.r Core.ZFC) {j : M → N} (hj : SetTheory.elementary W.r V.r j)
    {G : {C // Hierarchy V C}} (dg : Defined V G) {k : ℕ} {s t g K b r τ d η}
    (req : realized V (image P j) G s t (V.num k) (j L) (j L₁) g K b)
    (fl : flat V (V.num (k+2)) K b (V.num (k+1)) r)
    (two : twoBelow V η (j L)) (ab : aboveOmega V K τ) (td : V.r τ (j P.δ))
    (re : realized V (image P j) G s t (V.num k) (j L) η g τ d) :
    Exceeds V G (j P.δ) (D01_09c5.keep (k+1)) ⟨τ,d⟩ ⟨K,r⟩ := by
  have F : modelsZF V.r := fun _ u => ZV _ (.inr u)
  obtain ⟨β,J,J₁,sv,lt,lj,sw⟩ := switchData (zfc h) ZV hj a ind two
  obtain ⟨φ,hφ⟩ := Uniform.ord.{u} (0 : Fin 1)
  have od : IsOrdinal V.r (j P.δ) := (hφ V ZV (j ∘ ![P.δ])).mp
    ((hj φ ![P.δ]).mp ((hφ W (zfc h) _).mpr
      ((ordinalRealize W.r (fun _ => P.δ) ()).2.1.mpr h.1.1.1)))
  obtain ⟨_,_,kc,ct⟩ := ab
  have kt := (ordMember (ord od) td).1 _ ct _ kc
  obtain ⟨x,y,ex,vx,ry,mt⟩ := higherFlat ZV dg sw sv req ((ord od).1 _ td _ kt) fl
  obtain ⟨_,l,m,z,sl,sm,ez,rz⟩ := re
  obtain rfl := succEq F sl (V.succ k)
  obtain rfl := succEq F sm (V.succ (k+1))
  obtain rfl := entriesUnique F ex ez vx rz.2.2.2.1.2.1
  exact ⟨kt,injectionValid F _,J₁,η,J,y,x,lt,lj,ry,rz,mt⟩

end Comparison

/-- The support occurs inside the code of the full unary measure set. -/
theorem supportBelow (F : modelsZF W.r) {δ} (e : Over W)
    (small : inV W e.E.graph δ) : W.r e.B.support δ := by
  obtain ⟨X,_,top⟩ := e.E.laws.top 1
  obtain ⟨a,d,_,hd,p,hp,c,hc,t,ht,ep⟩ := e.E.codes.1 X
  have inc : ∀ x, e.B.r x d ↔ e.B.r x e.B.support := fun x =>
    ⟨hd.1 x,fun hx => (hd.2 ⟨x,hx⟩).mpr ((top (fun _ => ⟨x,hx⟩)).mp trivial)⟩
  have h₁ := (ep t).mpr (.inr rfl)
  have h₂ := (ht d).mpr (.inr rfl)
  have o : IsOrdinal e.B.r e.B.support := e.B.large.ord
  rw [e.ambient] at inc hp h₁ h₂ o
  have low := down F (down F (down F small hp) h₁) h₂
  rw [setExt F inc] at low
  exact ordLt F o low

theorem supplyAlong (supply : EvenRound.supplyExpected.{u})
    {H : {C // Hierarchy W C}} {A L L₁} (h : assumptions W P A) (dh : Defined W H)
    (ind : indiscernibles W P H L L₁)
    {n : ℕ} (B : ThroughOdd W P n) {a} (ha : a ≤ 2*n+1)
    {V : World (B.t.M a).X} (ev : V.r = (B.t.M a).r)
    {G : {C // Hierarchy V C}} (dg : Defined V G) {k : ℕ} {s t g K b r τ d η}
    (req : realized V (image P (B.j a)) G s t (V.num k) (B.j a L) (B.j a L₁) g K b)
    (fl : flat V (V.num (k+2)) K b (V.num (k+1)) r)
    (er : Internal.Elastic V (V.num (k+1)) r)
    (two : twoBelow V η (B.j a L)) (ab : aboveOmega V K τ) (td : V.r τ (B.j a P.δ))
    (re : realized V (image P (B.j a)) G s t (V.num k) (B.j a L) η g τ d) :
    Exceeds V G (B.j a P.δ) (D01_09c5.keep (k+1)) ⟨τ,d⟩ ⟨K,r⟩ ∧
    ∃ e : Over V, inV V e.E.graph (B.j a P.δ) ∧ e.B.κ = K ∧
      aboveOmega V τ e.B.support ∧ Inacc V e.B.support ∧ ExactStrength V e e.B.support ∧
      W.r (B.p a e.B.support) P.δ ∧
      (∀ i c, B.t.At i c → W.r (B.p i c.B.support) (B.p a e.B.support)) ∧
      ∃ y, D01_09c4.Changed.{u,u} V e ⟨K,r⟩ (D01_09c5.keep (k+1)) ⟨τ,d⟩ y := by
  have j : SetTheory.elementary W.r V.r (B.j a) := by rw [ev]; exact B.elem a ha
  have ZV : SetTheory.models V.r Core.ZFC := by
    rw [ev]
    exact modelsAt (D := B.t.M a) (zfc h) (B.elem a ha)
  have F : modelsZF V.r := fun _ u => ZV _ (.inr u)
  have cmp := comparisonAlong h dh ind ZV j dg req fl two ab td re
  have ip : initialSlots V (V.num (k+1)) (V.num (k+2))
      (injectionCode V (D01_09c5.keep (k+1))) := by
    refine ⟨injectionValid F _,?_⟩
    intro i hi
    obtain ⟨u,rfl⟩ := numIndex hi
    exact vectorGet F (fun i : Fin (k+1) => V.num i.val) u
  obtain ⟨β,bd,ib,_,above⟩ := fixedBound h B ha (b := τ) (by rwa [← ev])
  have low : V.r (B.j a β) (B.j a P.δ) := (j (Core.mem (0 : Fin 2) 1) ![β,P.δ]).mp bd
  obtain ⟨_,l,pl,e,sm,eq,bs,ls,ins,str,change⟩ :=
    supply V ZV G (k+1) _ _ _ _ _ _ _ ip er cmp td low
  refine ⟨cmp,e,sm,eq,⟨l,pl.1,pl.2.1,ls⟩,ins,str,?_,?_,change⟩
  · rw [← B.delta a ha]
    apply (B.view a ha).mem.mpr
    rw [← ev]
    exact supportBelow F e sm
  · have lt : W.r β (B.p a e.B.support) := by
      rw [← fixedInaccessible (zfc h) B ib above a ha]
      apply (B.view a ha).mem.mpr
      rwa [← ev]
    have o : isOrdSet (B.t.M a).r e.B.support := by
      rw [← ev]
      exact (cardinalOfInacc ins).1.1
    exact fun i c hc => ((B.view a ha).ord (zf h) o).1 _ lt _ (above i c hc)

section Projection
variable {R : M → M → Prop}

theorem identityTerm (F : modelsZF W.r) (d : Def₂ W.r R)
    (h : ∀ u v, R u v → u = v) :
    ∀ s u v, Internal.term W false R s u v → u = v := by
  refine pairInduction F ?_ ?_
  · intro α i
    repeat' first | refine dTerm F false d _ _ _ | refine deq _ _ _ | apply D.all | apply D.imp
  intro s ih u v r
  rcases termStep F r with ⟨_,e⟩ | ⟨a,b,rfl,⟨rfl,rfl⟩|⟨i,j,rfl,t,rfl⟩⟩
  · exact h _ _ e
  · rfl
  · exact congrArg (W.pair (W.num 1)) ((ih a b rfl).1 _ _ t)

theorem identityAtom (F : modelsZF W.r) (h : ∀ u v, R u v → u = v)
    {c b} (a : Internal.atom W R c b) : c = b := by
  have args {n x y} (hn : Internal.NatCode W n) (g : Internal.args W R n x y) : x = y := by
    apply vecExt F hn g.1 g.2.1
    intro i hi
    obtain ⟨v,w,hv,hw,r⟩ := g.2.2 i hi
    obtain rfl := h _ _ r
    exact ⟨_,hv,hw⟩
  rcases a with ⟨rfl,rfl⟩ | ⟨t,v,w,y,z,_,rfl,r,s,rfl⟩ |
    ⟨i,j,p,v,w,x,y,z,u,hp,rfl,r,s,g,rfl⟩ | ⟨i,v,w,x,y,z,u,hi,rfl,r,s,g,rfl⟩
  · rfl
  · rw [h _ _ r,h _ _ s]
  · rw [h _ _ r,h _ _ s,args hp.1 g]
  · rw [h _ _ r,h _ _ s,args hi g]

theorem identityRename (F : modelsZF W.r) (d : Def₂ W.r R)
    (h : ∀ u v, R u v → u = v) : ∀ c s b, Ren W R s c b → c = b := by
  refine pairInduction F ?_ ?_
  · intro α i
    repeat' first | refine dRen F d _ _ _ | refine deq _ _ _ | apply D.all | apply D.imp
  intro c ih s b r
  rcases (renEq F).mp r with a | ⟨i,j,k,l,rfl,rfl,u,v⟩ | ⟨i,j,rfl,rfl,u⟩
  · exact identityAtom F (identityTerm F d h s) a
  · obtain ⟨p,q⟩ := (ih _ _ rfl).2 _ _ rfl
    rw [p _ _ u,q _ _ v]
  · rw [(ih _ _ rfl).1 _ _ u]

theorem slotsMem (F : modelsZF W.r) {n l p} (κ b : M)
    (ip : initialSlots W l n p) (c : M) :
    c ∈ Internal.slots W l n p κ b ↔ Internal.legal W l κ c ∧ W.r c b := by
  have free : Internal.free W l κ (some p) none = Internal.free W l κ none none := by
    funext v w
    apply propext
    apply or_congr _ Iff.rfl
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    apply and_congr_right
    intro _
    apply exists_congr
    intro j
    apply and_congr_left
    intro _
    exact ⟨fun g => getUnique F g (ip.2 i hi),fun h => by
      change j = i at h
      exact h.symm ▸ ip.2 i hi⟩
  have fixed (u v) (h : Internal.free W l κ none none u v) : u = v := by
    rcases h with ⟨i,_,rfl,j,e,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩
    · exact congrArg (W.pair (W.num 0)) (Eq.symm e)
    all_goals rfl
  change (_ ∧ ∃ d, Ren W (Internal.free W l κ (some p) none) _ c d ∧ W.r d b) ↔ _
  rw [free]
  constructor
  · rintro ⟨_,v,g,hv⟩
    obtain rfl := identityRename F (dFree F _ _ _ _) fixed c _ v g
    exact ⟨g,hv⟩
  · exact fun h => ⟨ip.1,c,h⟩

end Projection

theorem flatMem (F : modelsZF W.r) {n κ b l r}
    (fl : flat W n κ b l r) (c : M) :
    W.r c r ↔ Internal.legal W l κ c ∧ W.r c b := by
  obtain ⟨_,p,ip,e⟩ := fl
  exact (Set.ext_iff.mp e c).trans (slotsMem F _ _ ip c)

theorem flatAcross {n : ℕ} (B : ThroughOdd W P n) {i a} (hi : i ≤ 2*n+1) (ha : a ≤ 2*n+1)
    {U : World (B.t.M i).X} {V : World (B.t.M a).X}
    (eu : U.r = (B.t.M i).r) (ev : V.r = (B.t.M a).r)
    (F : modelsZF U.r) (G : modelsZF V.r) {k : ℕ} {κ b r K b' r'}
    (fl : flat U (U.num (k+1)) κ b (U.num k) r)
    (eb : B.p a b' = B.p i b) (er : B.p i r = B.p a r')
    (agree : ∀ c c', U.r c b → B.p i c = B.p a c' →
      (Internal.legal U (U.num k) κ c ↔ Internal.legal V (V.num k) K c')) :
    flat V (V.num (k+1)) K b' (V.num k) r' := by
  have ip : initialSlots V (V.num k) (V.num (k+1)) (injectionCode V (D01_09c5.keep k)) := by
    refine ⟨injectionValid G _,?_⟩
    intro j hj
    obtain ⟨u,rfl⟩ := numIndex hj
    exact vectorGet G (fun j : Fin k => V.num j.val) u
  refine ⟨V.succ k,_,ip,?_⟩
  ext c'
  apply Iff.trans _ (slotsMem G K b' ip c').symm
  change V.r c' r' ↔ _
  rw [ev,← (B.view a ha).mem,← er,← (B.view a ha).mem,eb,
    (B.view i hi).members,(B.view i hi).members,← eu]
  constructor
  · rintro ⟨c,cr,e⟩
    obtain ⟨lc,cb⟩ := (flatMem F fl c).mp cr
    exact ⟨(agree c c' cb e).mp lc,c,cb,e⟩
  · rintro ⟨lc,c,cb,e⟩
    exact ⟨c,(flatMem F fl c).mpr ⟨(agree c c' cb e).mpr lc,cb⟩,e⟩

/-- Intermediate assembly. The final implication isolates the syntactic
agreement still needed for the actual pair of charts. -/
theorem jointSupply (odd : TwoLinesOddExtension.expected.{u})
    (step : EvenRound.stepExpected.{u}) (supply : EvenRound.supplyExpected.{u}) :
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ (s : List (Letter W P)) (d : Diagram W P T R s) (_hD : PrefixAgreement.Rounds W d.D.t d.D.p) (m h : ℕ) (z t v : M),
    Prepared d L m h z t v →
    ∃ B U V G q κ b K b' g u, OddExtension d L L₁ Γ m h z t B U V G q κ b K b' g u ∧
    let n := s.length
    let k := h+1
    let i := 2*n
    let a := i+1
    let J := B.j a
    ∃ r r' τ d η, flat U (U.num (k+2)) κ b (U.num (k+1)) r ∧
      B.p i r = B.p a r' ∧ Internal.Elastic V (V.num (k+1)) r' ∧
      twoBelow V η (J L) ∧ aboveOmega V K τ ∧ V.r τ (J P.δ) ∧ Inacc V τ ∧ Inacc W (B.p a τ) ∧
      Internal.Elastic V (V.num (k+2)) d ∧
      realized V (image P J) G (J z) (J t) (V.num k) (J L) η g τ d ∧
      W.r P.θ (B.p a K) ∧
      (∀ c, B.t.At i c → Iteration.Smaller (S := B.t.M a) (T := B.t.M i) K c.B.support) ∧
      ((∀ c c', U.r c b → B.p i c = B.p a c' →
          (Internal.legal U (U.num (k+1)) κ c ↔ Internal.legal V (V.num (k+1)) K c')) →
        Exceeds V G (J P.δ) (D01_09c5.keep (k+1)) ⟨τ,d⟩ ⟨K,r'⟩ ∧
        ∃ e : Over V, inV V e.E.graph (J P.δ) ∧ e.B.κ = K ∧
          aboveOmega V τ e.B.support ∧ Inacc V e.B.support ∧ ExactStrength V e e.B.support ∧
          W.r (B.p a e.B.support) P.δ ∧
          (∀ i c, B.t.At i c → W.r (B.p i c.B.support) (B.p a e.B.support)) ∧
          ∃ y, D01_09c4.Changed.{u,u} V e ⟨K,r'⟩ (D01_09c5.keep (k+1)) ⟨τ,d⟩ y) := by
  intro M _ W P H dh A h T L L₁ R Γ lt ind con s d hD m h' z t v prep
  obtain ⟨B,U,V,G,q,κ,b,K,b',g,u,ext,r,r',τ,w,η,fl,pr,er,two,ab,td,iv,iw,el,re⟩ :=
    jointRealization odd step W P H dh A h T L L₁ R Γ lt ind con s d hD m h' z t v prep
  refine ⟨B,U,V,G,q,κ,b,K,b',g,u,ext,r,r',τ,w,η,fl,pr,er,two,ab,td,iv,iw,el,re,?_⟩
  obtain ⟨_,_,_,_,_,_,eu,ev,dg,qr,qn,_,req,ck,cb,bd,_,_,real⟩ := ext
  let i := 2*s.length
  let a := i+1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,_,_,_,_,_,ek,_,θ,_,_,lt',_⟩ :=
    step W P H dh A h T L L₁ R Γ lt ind con s.length (h'+1) B U V eu ev G dg
      q κ b K b' (B.j a z) (B.j a t) g qr qn req ck cb bd real
  rw [ek] at θ lt'
  refine ⟨θ,lt',?_⟩
  intro agree
  have F : modelsZF U.r := by
    rw [eu]
    exact fun σ u => modelsAt (D := B.t.M i) (zfc h) (B.elem i (Nat.le_succ i)) σ (.inr u)
  have FV : modelsZF V.r := by
    rw [ev]
    exact fun σ u => modelsAt (D := B.t.M a) (zfc h) (B.elem a le_rfl) σ (.inr u)
  have vf := flatAcross B (Nat.le_succ i) le_rfl eu ev F FV fl cb pr agree
  exact supplyAlong supply h dh ind B le_rfl ev dg real vf er two ab td re


/-- Apply the universal return clause to the response selected using the
root archive. The default response only witnesses the bound on K. -/
theorem chooseEven_conditional (odd : TwoLinesOddExtension.expected.{u})
    (even : EvenRound.Expected.extendWithHistory.{u}) :
    TwoLinesEvenChoice.expected.{u} := by
  intro M _ W P H dh A h T L L₁ R Γ lt ind con s d hD m h' z t v prep
  obtain ⟨B,U,V,G,q,κ,b,K,b',g,u,ext⟩ :=
    odd W P H dh A h T L L₁ R Γ lt ind con s d hD m h' z t v prep
  refine ⟨B,U,V,G,q,κ,b,K,b',g,u,ext,?_⟩
  obtain ⟨_,_,_,_,_,_,eu,ev,dg,qr,qn,_,req,ck,cb,bd,_,_,real⟩ := ext
  let a := 2*s.length+1
  obtain ⟨r,r',fl,pr,fv,er,⟨_,_,_,⟨_,above,td,_⟩,_⟩,finish⟩ :=
    even W P H dh A h T L L₁ R Γ lt ind con s.length (h'+1) B U V eu ev G dg
      q κ b K b' (B.j a z) (B.j a t) g qr qn req ck cb bd real
  have ZV : SetTheory.models V.r Core.ZFC := by
    rw [ev]
    exact modelsAt (D := B.t.M a) (zfc h) (B.elem a le_rfl)
  have form : Uniform.U.{u} (fun W (e : Fin 2 → _) =>
      IsOrdinal W.r (e 0) ∧ Internal.Succ W (e 0) (e 1)) := by
    unfold Internal.Succ
    repeat' first | apply Uniform.ord | apply Uniform.mem | apply Uniform.eq |
      apply Uniform.U.and | apply Uniform.U.all | apply Uniform.U.iff | apply Uniform.U.or
  have ol : IsOrdinal V.r (B.j a L) ∧ Internal.Succ V (B.j a L) (B.j a L₁) := by
    obtain ⟨φ,hφ⟩ := form
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,dom,_,_,_,_,_,_,ls,_⟩ := ind
    apply (hφ V ZV (B.j a ∘ ![L,L₁])).mp
    rw [ev]
    exact (B.elem a le_rfl φ ![L,L₁]).mp ((hφ W (zfc h) _).mpr ⟨dom.1,ls⟩)
  have od := (cardinalOfInacc (manyAt h B (a := a) le_rfl ev).1).1.1
  obtain ⟨c,_,kc,ct⟩ := above
  have kd := od.1 c (od.1 _ td _ ct) _ kc
  obtain ⟨τ,w,η,two,ab,low,iv,iw,el,re⟩ :=
    elasticResponse h B (a := a) le_rfl ev ol.2 ol.1 real kd
  exact ⟨r,r',τ,w,η,fl,pr,fv,er,two,ab,low,iv,iw,el,re,
    finish τ w η ⟨two,ab,low,iv,el,re⟩⟩

end PC2D1.FND06.TwoLinesEvenChoice

universe v8_closure_f4e8597586c188d6_u0
theorem _root_.«PC2D1».«FND06».«TwoLinesEvenChoice».«chooseEven» : _root_.«PC2D1».«FND06».«TwoLinesEvenChoice».«expected».{v8_closure_f4e8597586c188d6_u0} :=
  @_root_.«PC2D1».«FND06».«TwoLinesEvenChoice».«chooseEven_conditional».{v8_closure_f4e8597586c188d6_u0} (@_root_.«PC2D1».«FND06».«TwoLinesOddExtension».«extendOdd».{v8_closure_f4e8597586c188d6_u0}) (@_root_.«PC2D1».«FND06».«EvenRound».«extendWithHistory».{v8_closure_f4e8597586c188d6_u0})
