import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OddLower
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FixedDelta

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.OddLower
open TypeRecords LiftData OddRound ResponseTree FixedDelta ExtenderTruth PreExtender
open D01_09c2 D01_09c4 DomainCopy
universe u
noncomputable section
variable {M N Q : Type u} [Nonempty M] [Nonempty N] [Nonempty Q]
  {W : World M} {U : World N} {E : Over U} {B : Base N Q} {F : Short B}
  {p : Q → M} {s : N → M} {ρ : ExtenderTruth.Rep B → Ordinal.{u}}

private theorem coincide (H : modelsZF W.r) {R : M → M → Prop} (d : Def₂ W.r R)
    (step : ∀ x y, R x y →
      (∀ a, W.r a x → ∃ b, W.r b y ∧ R a b) ∧
      (∀ b, W.r b y → ∃ a, W.r a x ∧ R a b)) :
    ∀ x y, R x y → x = y := by
  refine setInduction H (P := fun x => ∀ y, R x y → x = y) ?_ ?_
  · apply D.all
    exact (d _ _).imp (deq _ _ _)
  intro x ih y h
  apply setExt H
  intro z
  constructor
  · intro hz
    obtain ⟨b,hb,r⟩ := (step x y h).1 z hz
    rwa [ih z hz b r]
  intro hz
  obtain ⟨a,ha,r⟩ := (step x y h).2 z hz
  rwa [← ih a ha z r]

omit [Nonempty N] in
private theorem both {σ : ExtenderTruth.Rep E.B → Ordinal.{0}} (fr : Fragment E.B)
    (d : N → Fn E.B) (hd : ∀ q i, value (d q) i = q)
    {f : Fn E.B} {b : E.B.Lg} {x : Ult E.E.toShort σ} {a v : N}
    (ta : DomainCopy.Trans E.B.s a) (tv : DomainCopy.Trans E.B.s v)
    (ha : Within f a) (hv : Within f v)
    (hx : edge E.E.toShort σ x (name E.E.toShort σ (f,b))) :
    ∃ g : Fn E.B, ∃ i, x = name E.E.toShort σ (g,i) ∧ Within g a ∧ Within g v := by
  obtain ⟨_,⟨m,i⟩,rfl⟩ := x
  obtain ⟨w,h⟩ := ((memIff fr E.E.toShort (m,i) (f,b)).mp
    ((member fr E.E.toShort σ _ _).mp hx)).point
  obtain ⟨g,j,e,t⟩ := SeedOrdinal.restrictRep fr E.E.toShort σ d hd f b _ hx (value m (w i))
  have bound (z) (tr : DomainCopy.Trans E.B.s z) (hz : Within f z) : Within g z := by
    intro l
    rcases t l with o|⟨k,o⟩
    · rw [o]
      exact tr _ (hz _) _ h
    exact tr _ (hz k) _ o
  exact ⟨g,j,e,bound a ta ha,bound v tv hv⟩

private def RawEval (W : World M) (p : Q → M) (s : N → M) (y : Ult F ρ → M)
    (t z : M) :=
  ∃ f : Fn B, ∃ i : B.Lg, kuratowski W.r (p f.val) (s i.val) t ∧
    y (name F ρ (f,i)) = z

/-- The same ambient pair is read by the supplier graph and by the target.
The two range bounds keep both readings available below every predecessor. -/
private def Join (W : World M) (ev : M → M → Prop) (C v a x z : M) :=
  ∃ f i t, t = W.pair f i ∧ ev t z ∧ graphValue W.r C t x ∧
    ∀ l w, graphValue W.r f l w → W.r w v ∧ W.r w a

private theorem joinDef (H : modelsZF W.r) {ev : M → M → Prop} (d : Def₂ W.r ev)
    (C v a : M) : Def₂ W.r (Join W ev C v a) := by
  intro α x z
  unfold Join
  repeat' first | refine d _ _ | apply dpair H | apply Codes.graphC | apply graphD
                | apply Codes.memC | apply D.ex | apply D.and | apply D.all | apply D.imp

omit [Nonempty M] [Nonempty N] [Nonempty Q] in
private theorem values {f : Fn B} {g : Fn E.B}
    (S : Shared F E.E.toShort (fun x z => p x = s z))
    (h : p f.val = s g.val) (i : B.K) : p (value f i) = s (value g (S.k i)) := by
  obtain ⟨a,b,u,v,t⟩ := S.common.val h (readVal f i)
  rw [(S.common.eq u (S.coord i)).mp rfl] at t
  rwa [← (g.property.1.2 _ (E.B.identify (S.k i)).property).unique t (readVal g _)]

private theorem joinIff (H : modelsZF W.r)
    (vp : View (base W) ⟨Q,inferInstance,B.s⟩ p)
    (vs : View (base W) ⟨N,inferInstance,U.r⟩ s)
    (S : Shared F E.E.toShort (fun x z => p x = s z))
    (sl : ∀ i, (S.l i).val = i.val)
    {L : ℕ → Q} {R : ℕ → N} (tl : Tower B L)
    (seg : ∀ j, Segment B E.B (fun x z => p x = s z) (L j) (R j))
    (y : Ult F ρ → M) (C a : N) (x z : M) :
    Join W (RawEval W p s y) (s C) (p (L 1)) (s a) x z ↔
      ∃ (f : Fn B) (g : Fn E.B) (i : B.Lg) (b : N),
        p f.val = s g.val ∧ Within g (R 1) ∧ Within g a ∧
        graphValue U.r C (U.pair g.val (S.l i).val) b ∧
        s b = x ∧ y (name F ρ (f,i)) = z := by
  have sm {x y} : W.r (s x) (s y) ↔ E.B.s x y := by rw [E.ground]; exact vs.mem
  have kp (g : Fn E.B) (i : B.Lg) :
      s (U.pair g.val (S.l i).val) = W.pair (s g.val) (s i.val) := by
    rw [sl]
    exact (pairExists W.r H _ _).unique (vs.pair (U.pairs _ _)) (W.pairs _ _)
  constructor
  · rintro ⟨u,j,_,rfl,⟨f,i,hf,rfl⟩,hx,bound⟩
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique (W.pairs u j) hf
    have bd (l) := bound _ _ (vp.graph (readVal f l))
    have small : Within f (L 1) := fun l => vp.mem.mp (bd l).1
    obtain ⟨g',hg⟩ := S.common.left (seg 4).related _ (tl.bound 1 f small)
    let g : Fn E.B := ⟨g',S.common.graph hg S.cut f.property⟩
    have fg : p f.val = s g.val := hg
    rw [fg,← kp] at hx
    obtain ⟨w,b,ew,eb,gv⟩ := vs.pull hx
    rw [vs.inj ew] at gv
    refine ⟨f,g,i,b,fg,?_,?_,gv,eb,rfl⟩
    · intro l
      obtain ⟨l,rfl⟩ := S.k.surjective l
      exact (S.common.mem (values S fg l) (seg 1).related).mp (small l)
    intro l
    obtain ⟨l,rfl⟩ := S.k.surjective l
    apply sm.mp
    rw [← values S fg l]
    exact (bd l).2
  rintro ⟨f,g,i,b,fg,hr,ha,hb,rfl,rfl⟩
  refine ⟨p f.val,s i.val,_,rfl,⟨f,i,W.pairs _ _,rfl⟩,?_,?_⟩
  · rw [fg,← kp]
    exact vs.graph hb
  intro l w hw
  obtain ⟨c,d,_,rfl,hcd⟩ := vp.pull hw
  have hc := (f.property.1.1 c).mpr ⟨d,hcd⟩
  obtain ⟨j,ej⟩ := B.identify.surjective ⟨c,hc⟩
  have ej' : ground (B := B) j = c := congrArg Subtype.val ej
  rw [← ej'] at hcd
  rw [(f.property.1.2 _ (B.identify j).property).unique hcd (readVal f j),
    values S fg j,show p (L 1) = s (R 1) from (seg 1).related]
  exact ⟨sm.mpr (hr _),sm.mpr (ha _)⟩

set_option maxHeartbeats 1400000 in
/-- Compare on the actual rank index of the parent quotient. Only the
supplier's internal graph is read using the small ordinal index. -/
private theorem compareImage (H : modelsZF W.r) (zu : SetTheory.models U.r Core.ZFC)
    (vp : View (base W) ⟨Q,inferInstance,B.s⟩ p)
    (vs : View (base W) ⟨N,inferInstance,U.r⟩ s)
    (S : Shared F E.E.toShort (fun x z => p x = s z))
    (sl : ∀ i, (S.l i).val = i.val)
    {L : ℕ → Q} {R : ℕ → N} (tl : Tower B L) (tr : Tower E.B R)
    (seg : ∀ j, Segment B E.B (fun x z => p x = s z) (L j) (R j))
    (fw : Common S.k (fun x z => p x = s z) (L 1))
    (bw : Common S.k.symm (fun z x => p x = s z) (R 1))
    (fr : Fragment B) (y : Ult F ρ → M)
    (dy : Def₂ W.r (RawEval W p s y))
    (vy : ∀ u t, W.r t (y u) ↔ ∃ v, edge F ρ v u ∧ y v = t)
    {o : Q} {r b : N} (rel : p o = s r) (small : B.s o (L 1))
    (im : Image U E r b) (f₀ : Fn B) (hf₀ : ∀ i, value f₀ i = o) (i₀ : B.Lg) :
    s b = y (name F ρ (f₀,i₀)) := by
  have fe : Fragment E.B := (classUltrapower.{u,0} (ub E)
    (by rw [E.ambient]; exact zu) E.E.toShort E.E.graph E.E.codes).1
  let σ : ExtenderTruth.Rep E.B → Ordinal.{0} := fun _ => 0
  obtain ⟨c,j,hc,hj,_⟩ := (ultrapower fr F ρ).embedding
  obtain ⟨d,k,hd,hk,_⟩ := (ultrapower fe E.E.toShort σ).embedding
  obtain ⟨D,diag,_,_,maps,reps⟩ :=
    compareSegment S fr fe ρ σ c d j k hc hj hd hk (seg 1) fw bw
  obtain ⟨a,C,cv,link,root⟩ := imageDiagram (fun _ h => zu _ (.inr h)) fe σ d k hd hk im
  let J := Join W (RawEval W p s y) (s C) (p (L 1)) (s a)
  have ji := joinIff H vp vs S sl tl seg y C a
  have lift {u q t} (du : D u q) (lt : links E σ a C q t)
      (g : Fn E.B) (i : E.B.Lg) (e : q = name E.E.toShort σ (g,i))
      (ga : Within g a) (gr : Within g (R 1)) : J (s t) (y u) := by
    obtain ⟨v,hv⟩ := S.common.right (seg 4).related _ (tr.bound 1 g gr)
    let f : Fn B := ⟨v,S.common.rev.graph hv S.cut g.property⟩
    have fg : p f.val = s g.val := hv
    obtain ⟨l,rfl⟩ := S.l.surjective i
    have hf : Within f (L 1) := fun i =>
      (S.common.mem (values S fg i) (seg 1).related).mpr (gr _)
    obtain ⟨t',ht⟩ := (cv.2.2 _ ((repWithin (e := E) g a).mpr ga) (S.l l)).1.exists
    have lk : links E σ a C q t' := ⟨g,_,ga,e,ht⟩
    exact (ji _ _).mpr ⟨f,g,l,t',fg,gr,ga,ht,congrArg s ((link.eq lk lt).mp rfl),
      congrArg y ((diag.eq (reps f g hf (values S fg) l) du).mpr e.symm)⟩
  have eq := coincide H (R := J) (joinDef H dy _ _ _) (by
    intro x z h
    obtain ⟨f,g,i,t,fg,gr,ga,ht,rfl,rfl⟩ := (ji _ _).mp h
    have hf : Within f (L 1) := fun l =>
      (S.common.mem (values S fg l) (seg 1).related).mpr (gr _)
    have df := reps f g hf (values S fg) i
    have lg : links E σ a C (name E.E.toShort σ (g,S.l i)) t := ⟨g,_,ga,rfl,ht⟩
    have ta : DomainCopy.Trans E.B.s a := by rw [E.ground]; exact cv.2.1
    have pred {q} (hq : edge E.E.toShort σ q (name E.E.toShort σ (g,S.l i))) :=
      both fe d hd ta (seg 1).trans' ga gr hq
    constructor
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := (vs.members _ _).mp hw
      obtain ⟨q,lq⟩ := link.right lg _ hv
      have mq := (link.mem lq lg).mpr hv
      obtain ⟨u,du⟩ := diag.right df _ mq
      obtain ⟨g',i',eq',ga',gr'⟩ := pred mq
      exact ⟨_,(vy _ _).mpr ⟨u,(diag.mem du df).mpr mq,rfl⟩,lift du lq g' i' eq' ga' gr'⟩
    intro w hw
    obtain ⟨u,hu,rfl⟩ := (vy _ _).mp hw
    obtain ⟨q,du⟩ := diag.left df _ hu
    have mq := (diag.mem du df).mp hu
    obtain ⟨v,lq⟩ := link.left lg _ mq
    obtain ⟨g',i',eq',ga',gr'⟩ := pred mq
    exact ⟨_,vs.mem.mpr ((link.mem lq lg).mp mq),lift du lq g' i' eq' ga' gr'⟩)
  have e : j o = name F ρ (f₀,i₀) := by
    rw [hj o i₀,same fr,eqIff fr]
    exact (bigTrue F).mono fun _ _ => (hc o _).trans (hf₀ _).symm
  rw [← e]
  apply eq
  apply lift (maps o r rel small) root (d r) ⟨E.B.κ,E.B.lt⟩ (hk _ _)
  · intro i
    rw [hd,E.ground]
    exact cv.1
  intro i
  rw [hd]
  exact (S.common.mem rel (seg 1).related).mp small

private def Evaluates (W : World M) (p : Q → M) (s : N → M)
    (B : Base N Q) (F : Short B) (j : Q → M) :=
  ∃ (r : ExtenderTruth.Rep B → Ordinal.{u}) (y : Ult F r → M),
    Def₂ W.r (RawEval W p s y) ∧
    (∀ u t, W.r t (y u) ↔ ∃ v, edge F r v u ∧ y v = t) ∧
    ∀ x, ∃ (f : Fn B) (i : B.Lg), (∀ l, value f l = x) ∧ j x = y (name F r (f,i))

private theorem present {S P Y : Iteration.Stage.{u}} {e : Iteration.Active S P Y}
    {s : S.X → M} {p : P.X → M} {y : Y.X → M}
    (v : View (base W) Y y)
    (d : Def₂ W.r (RawEval W p s (F := e.F) (ρ := e.rank) (y ∘ e.repr)))
    {A : Base S.X P.X} {G : Short A} (ba : e.B = A) (fa : HEq e.F G) :
    Evaluates W p s A G (y ∘ e.map) := by
  subst A
  obtain rfl := eq_of_heq fa
  refine ⟨e.rank,y ∘ e.repr,d,?_,fun x => ⟨e.const x,⟨_,e.B.lt⟩,e.constant x,rfl⟩⟩
  intro u t
  have mem (z) : edge e.F e.rank z u ↔ Y.r (e.repr z) (e.repr u) :=
    e.iso (Core.mem (0 : Fin 2) 1) ![z,u]
  constructor
  · intro h
    obtain ⟨a,ha,at'⟩ := (v.members _ _).mp h
    obtain ⟨z,rfl⟩ := e.repr.surjective a
    exact ⟨z,(mem z).mpr ha,at'⟩
  rintro ⟨z,hz,rfl⟩
  exact v.mem.mpr ((mem z).mp hz)

private theorem readRequest {Y : Iteration.Stage.{u}} {y : Y.X → M}
    (zw : SetTheory.models W.r Core.ZFC) (v : View (base W) Y y)
    (Z : World Y.X) (zr : Z.r = Y.r) {n m} (i : Fin n ↪ Fin m)
    {κ b : M} {τ d : Y.X} (low : Lower W i ⟨κ,b⟩ ⟨y τ,y d⟩) :
    ∃ K b', y K = κ ∧ y b' = b ∧ Lower Z i ⟨K,b'⟩ ⟨τ,d⟩ := by
  let hit := fun x => ∃ w, y w = x
  have down {x z} (h : hit x) (m : W.r z x) : hit z := by
    obtain ⟨w,rfl⟩ := h
    obtain ⟨u,_,e⟩ := (v.members _ _).mp m
    exact ⟨u,e⟩
  have split {x z} (h : hit (W.pair x z)) : hit x ∧ hit z := by
    obtain ⟨_,_,c,hc,hp⟩ := W.pairs x z
    have t := down h ((hp c).mpr (.inr rfl))
    exact ⟨down t ((hc x).mpr (.inl rfl)),down t ((hc z).mpr (.inr rfl))⟩
  obtain ⟨K,ek⟩ := down ⟨τ,rfl⟩ low.1
  have t := down ⟨d,rfl⟩ low.2
  simp only [code,nameCode,pack] at t
  have a := (split (split (split (split t).2).2).2).2
  have w := (split (split a).1).2
  obtain ⟨b',eb⟩ := (split (split w).2).2
  refine ⟨K,b',ek,eb,?_⟩
  have mem : ∀ x z, W.r z (y x) ↔ ∃ u, Z.r u x ∧ y u = z := by
    rw [zr]
    exact v.members
  apply (D01_09c2.absolute Z W zw ⟨y,v.inj⟩ mem i ⟨K,b'⟩ ⟨τ,d⟩).2.mpr
  change Lower W i ⟨y K,y b'⟩ ⟨y τ,y d⟩
  rwa [ek,eb]

/-- The old record premise at the application in the odd round follows
directly from its internal realization, with no choice of an external tuple. -/
theorem recordOfPrior (z : SetTheory.models W.r Core.ZFC)
    {A : M → Stage M} {η δ x τ d : M} {k : ℕ}
    (h : Internal.Realizes W A η δ (W.num (k+2)) x τ d) :
    Record W (⟨τ,d⟩ : Fields M (k+2)) :=
  ⟨numNat (fun _ a => z _ (.inr a)) _,h.1,
    fun t ht => ((Set.ext_iff.mp h.2.2.2.2 t).mp ht).1⟩

set_option maxHeartbeats 1000000 in
theorem identify_conditional : Expected.identify.{u} := by
  intro M _ W zw P n m mn D hD i a U V ur vr τ E T Y e y he hf _ step names _ Z zr _
    d c dc k ins κ b w old _ changed
  have zu : SetTheory.models U.r Core.ZFC := by
    rw [ur]
    exact hD.1.zfc i le_rfl
  have zv : SetTheory.models V.r Core.ZFC := by
    rw [vr]
    exact hD.1.zfc a (by dsimp [a]; omega)
  have vp : View (base W) ⟨_,inferInstance,T.B.s⟩ (D.p a) := by
    rw [T.parent]
    exact step.parent
  have vs : View (base W) ⟨_,inferInstance,U.r⟩ (D.p i) := by
    rw [ur]
    exact step.supplier
  obtain ⟨ρ,q,dq,vq,constants⟩ := present (e := e) (p := D.p a) (s := D.p i)
    step.target names he hf
  have identifyField {x t r} (rel : D.p a x = D.p i t) (sm : T.B.s x (T.left 1))
      (im : Image U E t r) : D.p i r = y (e.map x) := by
    obtain ⟨f,j,hf',eq⟩ := constants x
    change D.p i r = (y ∘ e.map) x
    rw [eq]
    exact compareImage (fun _ h => zw _ (.inr h)) zu vp vs T.shared T.l T.tower T.tower'
      T.segment T.forward T.backward T.fragment q dq vq rel sm im f hf' j
  have cut : D.p a τ = D.p i E.B.κ := by
    rw [← T.cut,← E.cut]
    exact T.shared.cut
  have sm : T.B.s τ (T.left 1) := by
    conv => lhs; rw [← T.cut]
    exact T.tower.power 0 _ T.tower.start
  have body : T.B.s d (T.left 1) := by
    apply T.tower.power 0
    intro x hx
    apply (T.start x).mpr
    rw [T.parent,← vr] at hx
    exact (D01_09c2.ranks V zv _ _ _ old).1 x hx
  have domEq := identifyField cut sm changed.1
  have bodyEq := identifyField dc body changed.2.1
  have low : Lower W ins ⟨D.p i κ,D.p i b⟩ ⟨D.p i w.dom,D.p i w.body⟩ :=
    (D01_09c2.absolute U W zw ⟨D.p i,vs.inj⟩ vs.members ins ⟨κ,b⟩ w).2.mp changed.2.2.1
  rw [domEq,bodyEq] at low
  exact readRequest zw step.target Z zr ins low

end
end PC2D1.FND06.OddLower

universe v8_closure_b0834cbd8aa9fdde_u0
theorem _root_.«PC2D1».«FND06».«OddLower».«identify» : _root_.«PC2D1».«FND06».«OddLower».«Expected».«identify».{v8_closure_b0834cbd8aa9fdde_u0} :=
  @_root_.«PC2D1».«FND06».«OddLower».«identify_conditional».{v8_closure_b0834cbd8aa9fdde_u0}
