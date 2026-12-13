import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopHorizontalFields
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopHorizontalScalars
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopHorizontalConnection

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace GeoVolumeTwo.Spencer
open Analytification GeoVolumeTwo.Differential AnalyticD Coordinates ScalarPull DOP01
open Specs.GeoVolumeTwo.DopParts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Lift
variable {X : Space} [Fact (good X)] {B : AnalyticFunctor} {O : Functions (An X)}
  {r : RegularMap X B O} {A : LeftModule X} {E : OModule O}
  {U W : X.left.Opens} {V T : Opens (An X)} {n : ℕ}

structure Atlas (a : Comparison r A E) (n : ℕ) where
  hs : SmoothVariety X
  hd : SmoothOfRelativeDimension n X.hom
  ho : Holomorphic X B O
  hf : IsFiniteLocallyFree A.M
  ha : ScalarExtension a
  c : AlgebraicConnection X A.M

/-- An algebraic bundle frame over an étale chart and the corresponding analytic coordinates. -/
structure Patch (r : RegularMap X B O) (A : LeftModule X) (n : ℕ) (V : Opens (An X)) where
  q : Frame A
  h : Above X V q.U
  g : Poly n →+* Γ(X.left,q.U)
  hg : localChart g
  b : Fin n → Operator O V
  chart : Chart (fun i => r.pull h (xs g i)) b

variable {a : Comparison r A E} (u : Atlas a n) (p : Patch r A n V)

def Patch.sub (j : T ≤ V) : Patch r A n T where
  q := p.q
  h := lower p.h j
  g := p.g
  hg := p.hg
  b i := cut j (p.b i)
  chart := by
    have t := p.chart.sub j
    have eq (f : Γ(X.left,p.q.U)) :
        restrict O.F j (r.pull p.h f) = r.pull (lower p.h j) f := by
      apply O.faithful
      funext x
      rw [O.natural,r.value,r.value]
    simp only [eq] at t
    exact t

/-- Contract the algebraic covariant derivatives with the analytic coordinate velocities. -/
def weight (Q : Operator O V) (s : Sections A p.q.U) :=
  ∑ i, E.mul (Hol.ev O Q (r.pull p.h (xs p.g i)))
    (a.pull p.h (u.c.nabla (DOP01.fieldD p.hg i) s))

def formula (Q : Operator O V) :
    (Fin p.q.d → Sec O.F V) →ₗ[ℂ] Sec E.F V where
  toFun f := ∑ j, (E.mul (Hol.ev O Q (f j)) (a.pull p.h (p.q.b j)) +
    E.mul (f j) (weight u p Q (p.q.b j)))
  map_add' := by
    intros
    simp only [Pi.add_apply,Hol.ev,map_add,LinearMap.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    abel
  map_smul' := by intros; simp [Hol.ev,Finset.smul_sum,smul_add]

def opLocal (Q : Operator O V) : Module.End ℂ (Sec E.F V) :=
  (formula u p Q).comp (LinearEquiv.ofBijective (combination a p.q p.h)
    (transport u.hf a u.ha p.q p.h)).symm.toLinearMap

lemma calcLocal (Q : Operator O V) (f : Fin p.q.d → Sec O.F V) :
    opLocal u p Q (comb a p.q p.h f) =
    ∑ j, (E.mul (Hol.ev O Q (f j)) (a.pull p.h (p.q.b j)) +
    E.mul (f j) (weight u p Q (p.q.b j))) := by
  exact congrArg (formula u p Q) ((LinearEquiv.ofBijective (combination a p.q p.h)
    (transport u.hf a u.ha p.q p.h)).symm_apply_apply f)

omit [Fact (good X)] in
lemma mulSwap (f g : Sec O.F V) (s : Sec E.F V) :
    E.mul f (E.mul g s) = E.mul g (E.mul f s) := by
  rw [← Module.End.mul_apply,← E.product,mulComm,E.product,Module.End.mul_apply]

lemma leib (Q : Operator O V) (q : VectorField Q) (g : Sec O.F V) (s : Sec E.F V) :
    opLocal u p Q (E.mul g s) =
      E.mul (Hol.ev O Q g) s + E.mul g (opLocal u p Q s) := by
  obtain ⟨f,rfl⟩ := (transport u.hf a u.ha p.q p.h).surjective s
  rw [comb_mul,calcLocal,calcLocal]
  simp only [comb,Hol.ev,q.2,map_sum,map_add,E.product,LinearMap.add_apply,
    Module.End.mul_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  abel


omit [Fact (good X)] in
lemma expansion (c : AlgebraicConnection X A.M) {g : Poly n →+* Γ(X.left,U)}
    (hg : localChart g) {D : Fin n → Op X U} (hd : partialFrame g D)
    {P : Op X U} (hp : AlgebraicField P) (s : Sections A U) :
    c.nabla P s = ∑ i, topEv U P (xs g i) • c.nabla (D i) s := by
  obtain ⟨f,e,_⟩ := (frameThm hg hd).2.2 _ (tanAlg hp)
  rw [e]
  simp only [frameEval hd]
  have aux (t : Finset (Fin n)) :
      c.nabla (∑ i ∈ t, mult (f i) * D i) s = ∑ i ∈ t, f i • c.nabla (D i) s := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty,Extension.nablaZero]; rfl
    | @insert i t h ih =>
      have v (j) := fieldScale (Extension.algOfTan (hd.1 j)) (f j)
      rw [Finset.sum_insert h,Finset.sum_insert h,c.add _ _ (v i)
        (Extension.derivSum c t _ v).1,endAdd,ih,c.scalar _ _ (Extension.algOfTan (hd.1 i))]
  exact aux _

lemma pullDown (h : Above X V U) (k : Above X V W) (i : W ≤ U)
    (s : Sections A U) : a.pull h s = a.pull k (rest A i s) := by
  have z := a.natural h k i (le_refl V) s
  rw [res_id] at z
  exact z

lemma weight_eq (i : W ≤ p.q.U) (k : Above X V W) {P : Op X W} {Q : Operator O V}
    (e : ExtendsField r k P Q) (s : Sections A p.q.U) :
    weight u p Q s = a.pull k (u.c.nabla P (rest A i s)) := by
  rw [expansion u.c (locSub p.hg i) (subPartial (fdFrame p.hg) i) e.1, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have eq : r.pull p.h (xs p.g j) = r.pull k (rs i (xs p.g j)) := by
    have z := Regular.pullRes r p.h k i (le_refl V) (xs p.g j)
    rw [res_id] at z
    exact z
  unfold Hol.ev
  rw [eq,e.2.2 _ _ le_rfl le_rfl k,a.scalar,pullDown (a := a) p.h k i]
  have d : rest A i (u.c.nabla (DOP01.fieldD p.hg j) s) =
      u.c.nabla (res i (DOP01.fieldD p.hg j)) (rest A i s) :=
    u.c.natural i _ (Extension.algOfTan ((fdFrame p.hg).1 j)) s
  rw [d]
  rfl

/-- An extending field acts correctly even on sections defined only over a smaller algebraic open. -/
lemma onPullSmall (i : W ≤ p.q.U) (k : Above X V W) {P : Op X W} {Q : Operator O V}
    (e : ExtendsField r k P Q) (s : Sections A W) :
    opLocal u p Q (a.pull k s) = a.pull k (u.c.nabla P s) := by
  obtain ⟨f,rfl⟩ := (p.q.bij W i).surjective s
  have eq : a.pull k (∑ j, f j • rest A i (p.q.b j)) =
      comb a p.q p.h (fun j => r.pull k (f j)) := by
    simp only [comb,map_sum,a.scalar,pullDown (a := a) p.h k i]
  rw [eq,calcLocal,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [weight_eq u p i k e,u.c.leibniz _ _ e.1,map_add,a.scalar,a.scalar,
    pullDown (a := a) p.h k i]
  unfold Hol.ev
  rw [e.2.2 _ _ le_rfl le_rfl k]

lemma onPull (h : Above X V U) {P : Op X U} {Q : Operator O V}
    (e : ExtendsField r h P Q) (s : Sections A U) :
    opLocal u p Q (a.pull h s) = a.pull h (u.c.nabla P s) := by
  let k : Above X V (U ⊓ p.q.U) := fun x => ⟨h x,p.h x⟩
  have i : U ⊓ p.q.U ≤ U := inf_le_left
  have d : ExtendsField r k (res i P) Q :=
    ⟨Extension.algOfTan (tanRes i (tanAlg e.1)),e.2.1,
      fun W T l => e.2.2 W T (l.trans i)⟩
  rw [pullDown (a := a) h k i,pullDown (a := a) h k i,onPullSmall u p inf_le_right k d]
  exact congrArg (a.pull k) (u.c.natural i _ e.1 s).symm



open HolExtension
include u in
lemma basisExt (i : Fin n) : ExtendsField r p.h (DOP01.fieldD p.hg i) (p.b i) := by
  obtain ⟨Q,e⟩ := Regular.extension r u.hd u.ho
    (Extension.algOfTan ((fdFrame p.hg).1 i)) p.h
  suffices Q = p.b i by rwa [← this]
  apply vecEqual p.chart e.2.1 (p.chart.field i)
  intro j
  rw [p.chart.dual]
  have v : Coordinates.commutator Q (r.pull p.h (xs p.g j)) = times O (Hol.ev O Q (r.pull p.h (xs p.g j))) := vectorComm e.2.1 (le_refl V) _
  rw [v,Hol.ev,e.2.2 _ _ le_rfl le_rfl p.h]
  have d : DOP01.fieldD p.hg i ⟨p.q.U,le_refl p.q.U⟩ (xs p.g j) =
      if i = j then 1 else 0 := (fdFrame p.hg).2 i j
  rw [d]
  split
  · have w : r.pull p.h 1 = O.one V := by
      apply O.faithful
      funext z
      rw [r.value,map_one,map_one,map_one,O.unit,Pi.one_apply]
    rw [w,timesUnit]
  · have w : r.pull p.h 0 = 0 := by
      apply O.faithful
      funext z
      rw [r.value,map_zero,map_zero,map_zero,map_zero,Pi.zero_apply]
    rw [w,timesZero]

include p in
lemma spanFields (R : Operator O V → Prop)
    (z : R 0)
    (add : ∀ P Q, VectorField P → VectorField Q → R P → R Q → R (P+Q))
    (scale : ∀ P f, VectorField P → R P → R (times O f * P))
    (base : ∀ i, R (p.b i))
    (Q : Operator O V) (q : VectorField Q) : R Q := by
  obtain ⟨f,e,_⟩ := Coordinates.frame p.chart Q q
  rw [e]
  have aux (t : Finset (Fin n)) : R (∑ i ∈ t, times O (f i) * p.b i) := by
    induction t using Finset.induction_on with
    | empty => rwa [Finset.sum_empty]
    | @insert i t h ih =>
      rw [Finset.sum_insert h]
      exact add _ _ (vectorScale (p.chart.field i) _)
        (vecSum (inducedAn (structureSheaf O)) t _ (fun j => vectorScale (p.chart.field j) (f j))).1
        (scale _ _ (p.chart.field i) (base i)) ih
  exact aux _

lemma localAdd (P Q : Operator O V) :
    opLocal u p (P+Q) = opLocal u p P + opLocal u p Q := by
  apply LinearMap.ext
  intro s
  obtain ⟨f,rfl⟩ := (transport u.hf a u.ha p.q p.h).surjective s
  rw [LinearMap.add_apply,calcLocal,calcLocal,calcLocal,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  simp only [weight,Hol.ev,Pi.add_apply,LinearMap.add_apply,map_add,Finset.sum_add_distrib]
  abel

lemma localZero : opLocal u p 0 = 0 := by
  have e := localAdd u p 0 0
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

lemma localScalar (P : Operator O V) (g : Sec O.F V) :
    opLocal u p (times O g * P) = E.mul g * opLocal u p P := by
  apply LinearMap.ext
  intro s
  obtain ⟨f,rfl⟩ := (transport u.hf a u.ha p.q p.h).surjective s
  rw [Module.End.mul_apply,calcLocal,calcLocal,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have eq (x : Sec O.F V) : Hol.ev O (times O g * P) x = O.mul g (Hol.ev O P x) := by
    change O.mul (restrict O.F le_rfl g) _ = _
    rw [res_id]
  simp only [weight,eq,E.product,Module.End.mul_apply,map_add,map_sum]
  simp only [mulSwap (E := E) g (f j)]

/-- Compare on the first chart’s coordinate fields and bundle generators. -/
lemma same (w : Patch r A n V) (Q : Operator O V) (q : VectorField Q) :
    opLocal u p Q = opLocal u w Q := by
  refine spanFields p (fun L => opLocal u p L = opLocal u w L) ?_ ?_ ?_ ?_ Q q
  · rw [localZero,localZero]
  · intro L M _ _ e d
    rw [localAdd,localAdd,e,d]
  · intro L f _ e
    rw [localScalar,localScalar,e]
  intro i
  apply LinearMap.ext
  intro s
  obtain ⟨f,rfl⟩ := (transport u.hf a u.ha p.q p.h).surjective s
  have e := basisExt u p i
  simp only [comb,map_sum,leib u p _ e.2.1,leib u w _ e.2.1,
    onPull u p p.h e,onPull u w p.h e]

lemma natLocal (j : T ≤ V) (Q : Operator O V) (q : VectorField Q) (s : Sec E.F V) :
    restrict E.F j (opLocal u p Q s) =
      opLocal u (p.sub j) (cut j Q) (restrict E.F j s) := by
  obtain ⟨f,rfl⟩ := (transport u.hf a u.ha p.q p.h).surjective s
  rw [calcLocal,comb_res]
  change _ = opLocal u (p.sub j) _ (comb a (p.sub j).q (p.sub j).h _)
  rw [calcLocal]
  have eq (f : Γ(X.left,p.q.U)) :
      restrict O.F j (r.pull p.h f) = r.pull (lower p.h j) f := by
    apply O.faithful
    funext x
    rw [O.natural,r.value,r.value]
  have nat (g : Sec O.F V) : restrict O.F j (Hol.ev O Q g) = Hol.ev O (cut j Q) (restrict O.F j g) := q.1 V le_rfl T j g
  simp only [weight,map_sum,map_add,E.natural,nat,eq,pull_res a p.h j]
  rfl


structure Piece (r : RegularMap X B O) (A : LeftModule X) (n : ℕ) (V : Opens (An X)) where
  S : Opens (An X)
  j : S ≤ V
  patch : Patch r A n S

include u in
lemma cover (V : Opens (An X)) : V ≤ ⨆ w : Piece r A n V, w.S := by
  intro x hx
  obtain ⟨U,hm,d,b,hb,Z,hz,k,_⟩ := pulledBasis X n
    u.hs u.hd B O u.ho r A u.hf E a u.ha x
  have h : Above X (V ⊓ Z) U := fun y => k ⟨y.val,y.property.2⟩
  obtain ⟨W,i,g,hg,T,j,ht,l,c,hc⟩ := Regular.refineChart r u.hd u.ho h ⟨x,hx,hz⟩
  let q : Frame A := ⟨W,d,fun t => rest A i (b t),by
    intro Y m
    simp only [rest2]
    exact hb Y (m.trans i)⟩
  have hg' : localChart g := fun _ m hw => subChart hg m hw
  exact Opens.mem_iSup.mpr ⟨⟨T,j.trans inf_le_left,⟨q,l,g,hg',c,hc⟩⟩,ht⟩

include u in
lemma eqLocal {s t : Sec E.F V}
    (e : ∀ w : Piece r A n V, restrict E.F w.j s = restrict E.F w.j t) : s = t :=
  E.F.eq_of_locally_eq' (fun w : Piece r A n V => w.S) V (fun w => homOfLE w.j)
    (cover u V) s t e

lemma glue (Q : Operator O V) (q : VectorField Q) (s : Sec E.F V) :
    ∃ t : Sec E.F V, ∀ w : Piece r A n V, restrict E.F w.j t =
      opLocal u w.patch (cut w.j Q) (restrict E.F w.j s) := by
  let f (w : Piece r A n V) := opLocal u w.patch (cut w.j Q) (restrict E.F w.j s)
  have h : TopCat.Presheaf.IsCompatible E.F.obj (fun w : Piece r A n V => w.S) f := by
    intro v w
    have i : v.S ⊓ w.S ≤ v.S := inf_le_left
    have j : v.S ⊓ w.S ≤ w.S := inf_le_right
    change restrict E.F i (opLocal u v.patch _ _) = restrict E.F j (opLocal u w.patch _ _)
    rw [natLocal u _ i _ (Regular.vecCut q v.j),natLocal u _ j _ (Regular.vecCut q w.j),
      res_comp,res_comp,same u _ (w.patch.sub j) _ (Regular.vecCut (Regular.vecCut q v.j) i)]
    rfl
  exact (E.F.existsUnique_gluing' (fun w : Piece r A n V => w.S) V
    (fun w => homOfLE w.j) (cover u V) f h).exists

def act (Q : Operator O V) (q : VectorField Q) : Module.End ℂ (Sec E.F V) where
  toFun s := (glue u Q q s).choose
  map_add' s t := by
    apply eqLocal u
    intro w
    rw [(glue u Q q _).choose_spec w,map_add,map_add,map_add,
      (glue u Q q s).choose_spec w,(glue u Q q t).choose_spec w]
  map_smul' c s := by
    apply eqLocal u
    intro w
    rw [(glue u Q q _).choose_spec w,map_smul,map_smul,RingHom.id_apply,map_smul,
      (glue u Q q s).choose_spec w]

open Classical in
def action : Action E := fun Q => if q : VectorField Q then act u Q q else 0

lemma eval (j : T ≤ V) (w : Patch r A n T) (Q : Operator O V) (q : VectorField Q)
    (s : Sec E.F V) : restrict E.F j (action u Q s) =
    opLocal u w (cut j Q) (restrict E.F j s) := by
  rw [action,dite_eq_left q]
  exact (glue u Q q s).choose_spec ⟨T,j,w⟩

def conn : Connection E where
  nabla := action u
  outside := by intro V Q h; rw [action,dite_eq_right h]
  add := by
    intro V P Q h k
    apply LinearMap.ext
    intro s
    apply eqLocal u
    intro w
    rw [LinearMap.add_apply,map_add,eval u w.j w.patch _ (vecAdd h k),
      eval u w.j w.patch _ h,eval u w.j w.patch _ k]
    exact congrArg (fun D : Module.End ℂ (Sec E.F w.S) => D (restrict E.F w.j s))
      (localAdd u w.patch (cut w.j P) (cut w.j Q))
  scalar := by
    intro V P g h
    apply LinearMap.ext
    intro s
    apply eqLocal u
    intro w
    rw [Module.End.mul_apply,E.natural,eval u w.j w.patch _ (vectorScale h g),
      eval u w.j w.patch _ h]
    change opLocal u w.patch (cut w.j (times O g) * cut w.j P) _ = _
    rw [cutTimes,localScalar,Module.End.mul_apply]
  leibniz := by
    intro V P g h s
    apply eqLocal u
    intro w
    rw [eval u w.j w.patch _ h,map_add,E.natural,E.natural,E.natural,
      eval u w.j w.patch _ h,h.1,leib u _ _ (Regular.vecCut h _)]
    rfl
  natural := by
    intro V T j Q q s
    apply eqLocal u
    intro w
    rw [res_comp,eval u _ w.patch _ q,eval u _ w.patch _ (Regular.vecCut q j),res_comp]
    rfl

lemma connPull (h : Above X V U) {P : Op X U} {Q : Operator O V}
    (e : ExtendsField r h P Q) (s : Sections A U) :
    (conn u).nabla Q (a.pull h s) = a.pull h (u.c.nabla P s) := by
  apply eqLocal u
  intro w
  have d : ExtendsField r (lower h w.j) P (cut w.j Q) :=
    ⟨e.1,Regular.restrictWorks r e.2 w.j⟩
  change restrict E.F w.j (action u Q _) = _
  rw [eval u _ w.patch _ e.2.1,pull_res a h w.j,pull_res a h w.j,onPull u _ _ d]


/-- Vanishing of curvature on a pair of fields. -/
def Preserves (c : Connection E) (P Q : Operator O V) : Prop :=
  c.nabla P * c.nabla Q - c.nabla Q * c.nabla P = c.nabla (P*Q-Q*P)

variable {P Q L : Operator O V} {c : Connection E}

omit [Fact (good X)] in
lemma Preserves.flip (h : Preserves c P Q) (hp : VectorField P) (hq : VectorField Q) :
    Preserves c Q P := by
  have e := c.add _ _ (vectorBracket hp hq) (vectorBracket hq hp)
  rw [sub_add_sub_cancel,sub_self,covZero] at e
  unfold Preserves at *
  rw [← h] at e
  exact add_left_cancel ((sub_add_sub_cancel _ _ _).trans ((sub_self _).trans e))

omit [Fact (good X)] in
lemma Preserves.add (h : Preserves c P Q) (k : Preserves c P L)
    (hp : VectorField P) (hq : VectorField Q) (hl : VectorField L) :
    Preserves c P (Q+L) := by
  unfold Preserves at *
  rw [c.add _ _ hq hl,mul_add,add_mul,add_sub_add_comm,h,k,
      mul_add,add_mul,add_sub_add_comm,c.add _ _ (vectorBracket hp hq) (vectorBracket hp hl)]

lemma prodBracket {R : Type} [Ring R] (x y z : R) :
    x * (y*z) - (y*z)*x = (x*y-y*x)*z + y*(x*z-z*x) := by
  simp only [sub_mul,mul_sub,mul_assoc]
  abel

omit [Fact (good X)] in
lemma Preserves.scale (h : Preserves c P Q) (hp : VectorField P) (hq : VectorField Q)
    (f : Sec O.F V) : Preserves c P (times O f * Q) := by
  have e : P * times O f - times O f * P = times O (Hol.ev O P f) :=
    vectorComm hp (le_refl V) f
  have d : c.nabla P * E.mul f - E.mul f * c.nabla P = E.mul (Hol.ev O P f) :=
    congrArg Prod.snd (pairLeib c hp f)
  unfold Preserves at *
  rw [c.scalar _ _ hq,prodBracket,d,h,prodBracket P,e,
    c.add _ _ (vectorScale hq _) (vectorScale (vectorBracket hp hq) _),
    c.scalar _ _ hq,c.scalar _ _ (vectorBracket hp hq)]

lemma preserveAll (c : Connection E) (hp : VectorField P)
    (base : ∀ i, Preserves c P (p.b i)) (hq : VectorField Q) : Preserves c P Q := by
  refine spanFields p (Preserves c P) ?_ ?_ ?_ base Q hq
  · simp [Preserves,covZero]
  · exact fun _ _ x y h k => h.add k hp x y
  · exact fun _ _ x h => h.scale hp x _

lemma commuteBasis (flat : AlgebraicFlat u.c) (i j : Fin n) :
    Preserves (conn u) (p.b i) (p.b j) := by
  let C := conn u
  let P := p.b i
  let Q := p.b j
  have hp := p.chart.field i
  have hq := p.chart.field j
  have he : P*Q = Q*P := (commuteFrame p.chart i j).eq
  have hs (s : Sections A p.q.U) :
      C.nabla P (C.nabla Q (a.pull p.h s)) = C.nabla Q (C.nabla P (a.pull p.h s)) := by
    have alg := (Extension.commFrame u.c flat (frameThm p.hg (fdFrame p.hg)) i j).eq
    unfold C P Q
    rw [connPull u _ (basisExt u p j),connPull u _ (basisExt u p i),
      connPull u _ (basisExt u p i),connPull u _ (basisExt u p j)]
    exact congrArg (a.pull p.h) (DFunLike.congr_fun alg s)
  change C.nabla P * C.nabla Q - C.nabla Q * C.nabla P = C.nabla (P*Q-Q*P)
  rw [he,sub_self,covZero,sub_eq_zero]
  apply LinearMap.ext
  intro s
  obtain ⟨f,rfl⟩ := (transport u.hf a u.ha p.q p.h).surjective s
  rw [Module.End.mul_apply,Module.End.mul_apply]
  simp only [comb,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have t : P ⟨V,le_refl V⟩ (Q ⟨V,le_refl V⟩ (f k)) = Q ⟨V,le_refl V⟩ (P ⟨V,le_refl V⟩ (f k)) :=
    congrArg (fun D : Operator O V => Hol.ev O D (f k)) he
  simp only [C.leibniz P _ hp,C.leibniz Q _ hq,map_add,hs,t]
  abel

lemma flatConn (flat : AlgebraicFlat u.c) : Flat (conn u) := by
  intro V P Q hp hq
  apply LinearMap.ext
  intro s
  apply eqLocal u
  intro w
  have x := Regular.vecCut hp w.j
  have y := Regular.vecCut hq w.j
  have e : Preserves (conn u) (cut w.j P) (cut w.j Q) := by
    refine preserveAll w.patch _ x ?_ y
    intro i
    exact (preserveAll w.patch _ (w.patch.chart.field i)
      (commuteBasis u w.patch flat i) x).flip (w.patch.chart.field i) x
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,map_sub,
    (conn u).natural _ _ hp,(conn u).natural _ _ hq,(conn u).natural _ _ hq,
    (conn u).natural _ _ hp,(conn u).natural _ _ (vectorBracket hp hq)]
  unfold Preserves at e
  exact DFunLike.congr_fun e (restrict E.F w.j s)

end Lift

theorem analytifyBundle (X : Space) [Fact (good X)] (n : ℕ) (hs : SmoothVariety X)
    (hd : SmoothOfRelativeDimension n X.hom) (A : LeftModule X)
    (hf : IsFiniteLocallyFree A.M) :
    ∃ (O : Functions (An X)) (M : DModule O), Analytifies n A M := by
  obtain ⟨B,O,ho,r,ext⟩ := regularFields X n hs hd
  obtain ⟨⟨E,a,ha⟩,bundle⟩ := extendScalars X n hs hd B O ho r A hf
  obtain ⟨c,⟨hc,flat⟩,_⟩ := algForward X hs A
  let u : Lift.Atlas a n := ⟨hs,hd,ho,hf,ha,c⟩
  obtain ⟨M,⟨h,ind⟩,_⟩ := anBackward X hs B O ho E (bundle E a ha)
    (Lift.conn u) (Lift.flatConn u flat)
  subst E
  refine ⟨O,M,hd,hs,B,ho,r,a,ha,ext,?_⟩
  intro U V h P Q e g s
  have d : (Lift.conn u).nabla Q = M.act Q := ind Q e.2.1
  rw [← d,(Lift.conn u).leibniz Q g e.2.1,Lift.connPull u h e]
  rw [show u.c.nabla P = A.act P from hc P e.1]

end GeoVolumeTwo.Spencer

