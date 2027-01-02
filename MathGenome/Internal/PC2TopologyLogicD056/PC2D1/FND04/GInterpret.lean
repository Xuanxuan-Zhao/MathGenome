import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GInterpret
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.GCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.GContext
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.LiftT

open CategoryTheory
universe u
namespace PC2D1.FND04.GInterpret
open GContext GCodes TheoryT TheoryT.Syntax Val
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {κ : Cardinal.{u}} {G H K : Context.{u+1}}
def large (κ : Cardinal.{u}) (F : Family G) : Rep κ F where
  ty := .big F
  iso := Iso.refl F
  terms := Equiv.refl _
  conjugate s := by
    refine GProducts.sec_ext (fun _ => rfl) ?_
    intro x y f
    dsimp [GProducts.Change.push, GProducts.Change.out, Ty.fam]
    simp
    rfl

def coded {F : Family G} (L : Labels κ F) : Rep κ F where
  ty := .small (codes L)
  iso := relabel L
  terms := termEquiv L
  conjugate _ := rfl

def productRep (h : κ.IsInaccessible) (A : Ty κ G) (B : A.Dep) :
    Rep κ (GProducts.product GProducts.strict (A := A.fam) B.fam) :=
  match A, B with
  | .small X, .small Y => coded (productLabels h X Y)
  | .small _, .big _ => large _ _
  | .big _, _ => large _ _

def sumRep (h : κ.IsInaccessible) (A : Ty κ G) (B : A.Dep) : Rep κ (GSums.S A.fam B.fam) :=
  match A, B with
  | .small X, .small Y => coded (sigmaLabels h X Y)
  | .small _, .big _ => large _ _
  | .big _, _ => large _ _

def pathRep (h : κ.IsInaccessible) (A : Ty κ G) (a b : Tm A) : Rep κ (GIdentity.identity a b) :=
  match A, a, b with
  | .small X, a, b => coded (idLabel h X a b)
  | .big _, _, _ => large _ _

def model (h : κ.IsInaccessible) : Model κ where
  code := ⟨asTerm,fromTerm,fun _ => rfl,fun _ => rfl⟩
  code_obj _ _ := rfl
  code_map := fun {_} _ {_ _} _ => HEq.rfl
  strict := GProducts.strict
  abs := GProducts.abstraction
  laws := GSums.laws
  pack := GSums.equiv
  packed _ _ _ := ⟨fun _ => rfl,fun _ => ⟨HEq.rfl,eqToHom_comp_heq _ _⟩⟩
  prod := productRep h
  sum := sumRep h
  path := pathRep h
  cp X Y := codes (productLabels h X Y)
  cs X Y := codes (sigmaLabels h X Y)
  ci X a b := codes (idLabel h X a b)
  dp _ _ := rfl
  ds _ _ := rfl
  di _ _ _ := rfl

variable {M : Model κ} {h : κ.IsInaccessible}

theorem term_same {A : Ty κ G} {a b : Tm A} (e : term A a = term A b) : a = b := by
  cases e
  rfl

theorem code_same {X Y : Codes κ G}
    (e : term (Ty.U κ G) (M.code X) = term (Ty.U κ G) (M.code Y)) : X = Y :=
  M.code.injective (term_same e)

theorem deterministic {ρ : Env κ G} {e v w} (d : Eval M ρ e v) (d' : Eval M ρ e w) : v = w := by
  induction d with
  | var h =>
    cases d' with
    | var k => rw [h] at k; cases k; rfl
  | univ => cases d'; rfl
  | el _ ih0 =>
    cases d' with
    | el h0 =>
      cases code_same (ih0 h0)
      rfl
  | pi _ _ ih0 ih1 =>
    cases d' with
    | pi h0 h1 =>
      cases Val.type.inj (ih0 h0)
      cases Val.type.inj (ih1 h1)
      rfl
  | sigma _ _ ih0 ih1 =>
    cases d' with
    | sigma h0 h1 =>
      cases Val.type.inj (ih0 h0)
      cases Val.type.inj (ih1 h1)
      rfl
  | lam _ _ _ ih0 ih1 ih2 =>
    cases d' with
    | lam h0 h1 h2 =>
      cases Val.type.inj (ih0 h0)
      cases Val.type.inj (ih1 h1)
      cases term_same (ih2 h2)
      rfl
  | app _ _ _ _ ih0 ih1 ih2 ih3 =>
    cases d' with
    | app h0 h1 h2 h3 =>
      cases Val.type.inj (ih0 h0)
      cases Val.type.inj (ih1 h1)
      cases term_same (ih2 h2)
      cases term_same (ih3 h3)
      rfl
  | pair _ _ _ _ ih0 ih1 ih2 ih3 =>
    cases d' with
    | pair h0 h1 h2 h3 =>
      cases Val.type.inj (ih0 h0)
      cases Val.type.inj (ih1 h1)
      cases term_same (ih2 h2)
      cases term_same (ih3 h3)
      rfl
  | fst _ _ _ ih0 ih1 ih2 =>
    cases d' with
    | fst h0 h1 h2 =>
      cases Val.type.inj (ih0 h0)
      cases Val.type.inj (ih1 h1)
      cases term_same (ih2 h2)
      rfl
  | snd _ _ _ ih0 ih1 ih2 =>
    cases d' with
    | snd h0 h1 h2 =>
      cases Val.type.inj (ih0 h0)
      cases Val.type.inj (ih1 h1)
      cases term_same (ih2 h2)
      rfl
  | ident _ _ _ ih0 ih1 ih2 =>
    cases d' with
    | ident h0 h1 h2 =>
      cases Val.type.inj (ih0 h0)
      cases term_same (ih1 h1)
      cases term_same (ih2 h2)
      rfl
  | refl _ _ ih0 ih1 =>
    cases d' with
    | refl h0 h1 =>
      cases Val.type.inj (ih0 h0)
      cases term_same (ih1 h1)
      rfl
  | based _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 =>
    cases d' with
    | based h0 h1 h2 h3 h4 h5 =>
      cases Val.type.inj (ih0 h0)
      cases term_same (ih1 h1)
      cases Val.type.inj (ih2 h2)
      cases term_same (ih3 h3)
      cases term_same (ih4 h4)
      cases term_same (ih5 h5)
      rfl
  | cPi _ _ ih0 ih1 =>
    cases d' with
    | cPi h0 h1 =>
      cases code_same (ih0 h0)
      cases code_same (ih1 h1)
      rfl
  | cSigma _ _ ih0 ih1 =>
    cases d' with
    | cSigma h0 h1 =>
      cases code_same (ih0 h0)
      cases code_same (ih1 h1)
      rfl
  | cId _ _ _ ih0 ih1 ih2 =>
    cases d' with
    | cId h0 h1 h2 =>
      cases code_same (ih0 h0)
      cases term_same (ih1 h1)
      cases term_same (ih2 h2)
      rfl

def Substitution (M : Model κ) : Prop :=
  ∀ {G H : Context.{u+1}} {ρ : Env κ G} {δ : Env κ H} {r : H ⥤ G} {σ e v},
    Acts M ρ δ r σ → Eval M ρ e v → Eval M δ (subst σ e) (v.sub r)

theorem res_comp (ρ : Env κ G) (r : H ⥤ G) (s : K ⥤ H) :
    res (res ρ r) s = res ρ (s ⋙ r) := by
  simp only [res,List.map_map]
  apply List.map_congr_left
  rintro ⟨A,a⟩ _
  cases A <;> rfl

theorem res_id (ρ : Env κ G) : res ρ (𝟭 G) = ρ := by
  induction ρ with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨A,a⟩ := p
    unfold res at *
    rw [List.map_cons,ih]
    cases A <;> rfl

theorem res_eval (S : Substitution M) {ρ : Env κ G} {e v} (d : Eval M ρ e v) (r : H ⥤ G) :
    Eval M (res ρ r) e (v.sub r) := by
  have h : Acts M ρ (res ρ r) r Expr.var := by
    intro i A a hi
    apply Eval.var
    simp [res,hi]
  simpa only [LiftT.varSub] using S h d

theorem Fits.rescale (S : Substitution M) {Γ} {ρ : Env κ G} (d : Fits M Γ ρ) (r : H ⥤ G) :
    Fits M Γ (res ρ r) := by
  induction d with
  | nil => exact .nil
  | cons _ a ih => exact .cons ih (res_eval S a r)

theorem generic_fits (S : Substitution M) {Γ} {ρ : Env κ G} (d : Generic M Γ ρ) :
    Fits M Γ ρ := by
  induction d with
  | nil => exact .nil
  | cons _ a ih => exact .cons (ih.rescale S _) (res_eval S a _)

def extendMap (A : Ty κ G) (r : H ⥤ G) (a : Tm (A.sub r)) : H ⥤ A.ext :=
  GContext.pair A.fam ⟨r,untag A r a⟩

theorem res_bind (ρ : Env κ G) (A : Ty κ G) (r : H ⥤ G) (a : Tm (A.sub r)) :
    res (bind ρ A) (extendMap A r a) = ⟨_,a⟩ :: res ρ r := by
  change _ :: res (res ρ _) _ = _
  rw [res_comp]
  cases A <;> rfl

theorem res_ext (ρ : Env κ G) (A : Ty κ G) (s : H ⥤ A.ext) :
    res (bind ρ A) s =
      ⟨A.sub (s ⋙ proj A.fam), retag A (s ⋙ proj A.fam) (split A.fam (H := H) s).2⟩ ::
        res ρ (s ⋙ proj A.fam) := by
  change _ :: res (res ρ _) _ = _
  rw [res_comp]
  cases A <;> rfl

theorem represents (S : Substitution M) {Γ} {ρ : Env κ G} {δ : Env κ H}
    (d : Generic M Γ ρ) (e : Fits M Γ δ) : ∃! r : H ⥤ G, res ρ r = δ := by
  induction d generalizing δ with
  | nil =>
    cases e
    obtain ⟨r,_,hr⟩ := terminal H
    exact ⟨r,rfl,fun s _ => hr s trivial⟩
  | @cons Γ G ρ x A _ ax ih =>
    cases e with
    | @cons _ δ _ B b fd bx =>
      obtain ⟨r,hr,ur⟩ := ih fd
      subst δ
      have eq : A.sub r = B := Val.type.inj (deterministic (res_eval S ax r) bx)
      subst B
      refine ⟨extendMap A r b,res_bind ρ A r b,?_⟩
      intro s hs
      rw [res_ext,List.cons.injEq] at hs
      have he := ur _ hs.2
      subst r
      have ea := eq_of_heq (Sigma.mk.inj hs.1).2
      rw [← ea]
      cases A <;> rfl

theorem acts_iff {ρ : Env κ G} {δ : Env κ H} {r : H ⥤ G} {σ} :
    Acts M ρ δ r σ ↔ ∀ i A a, (res ρ r)[i]? = some ⟨A,a⟩ → Eval M δ (σ i) (term A a) := by
  constructor
  · intro w i A a hi
    rw [res,List.getElem?_map] at hi
    obtain ⟨⟨B,b⟩,hb,hba⟩ := Option.map_eq_some_iff.mp hi
    cases hba
    exact w _ _ _ hb
  · intro w i A a hi
    apply w
    simp [res,hi]

theorem acts_bind {ρ : Env κ G} {δ : Env κ H} {A : Ty κ G} {r : H ⥤ A.ext} {σ t} :
    Acts M (bind ρ A) δ r (env 0 (t :: σ)) ↔
    Acts M ρ δ (r ⋙ proj A.fam) (env 0 σ) ∧
    Eval M δ t (term _ (retag A (r ⋙ proj A.fam) (split A.fam (H := H) r).2)) := by
  rw [acts_iff, res_ext,acts_iff]
  constructor
  · intro w
    exact ⟨fun i => w (i+1), w 0 _ _ rfl⟩
  · rintro ⟨w,u⟩ (_|i) B b hb
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at hb
      cases hb
      exact u
    · exact w i _ _ hb

def RulesHold (M : Model κ) := ∀ j, Provable fragment j → Sound M j

theorem actuals (S : Substitution M) (R : RulesHold M) {Γ Δ σ} {ρ : Env κ G} {δ : Env κ H}
    (d : Generic M Γ ρ) (e : Fits M Δ δ) (ts : TypedSub fragment Δ Γ σ) :
    ∃! r : H ⥤ G, Acts M ρ δ r (env 0 σ) := by
  induction ts generalizing G with
  | nil =>
    cases d
    obtain ⟨r,_,hr⟩ := terminal H
    exact ⟨r,by intro i A a hi; simp at hi,fun s _ => hr s trivial⟩
  | @cons Γ σ x t _ _ tm ih =>
    cases d with
    | @cons _ G ρ _ A prev ax =>
      obtain ⟨r,hr,ur⟩ := ih prev
      obtain ⟨v,hv,hc⟩ := R _ tm δ e
      cases v with
      | type => contradiction
      | term B b =>
        have hB : A.sub r = B := Val.type.inj (deterministic (S hr ax) hc)
        subst B
        refine ⟨extendMap A r b,acts_bind.mpr ⟨hr,?_⟩,?_⟩
        · cases A <;> exact hv
        · intro s hs
          obtain ⟨ht,hu⟩ := acts_bind.mp hs
          have he := ur _ ht
          subst r
          have ea := term_same (deterministic hu hv)
          rw [← ea]
          cases A <;> rfl

theorem assemble (S : Substitution M) (R : RulesHold M) : Interpretation M :=
  ⟨deterministic,S,R,generic_fits S,represents S,actuals S R⟩

theorem val_id (v : Val κ G) : v.sub (𝟭 G) = v := by
  cases v with
  | type A => cases A <;> rfl
  | term A a => cases A <;> rfl

theorem weaken (S : Substitution M) {ρ : Env κ G} {e v} (d : Eval M ρ e v)
    (p : Σ A : Ty κ G, Tm A) : Eval M (p :: ρ) (up 1 e) v := by
  have w : Acts M ρ (p :: ρ) (𝟭 G) (fun i => Expr.var (i+1)) := by
    intro i A a hi
    rw [val_id]
    exact .var hi
  simpa only [LiftT.shiftVar,val_id] using S w d

theorem lookup (S : Substitution M) {Γ : Ctx} {ρ : Env κ G} {i x}
    (f : Fits M Γ ρ) (hx : Γ[i]? = some x) :
    ∃ A a, ρ[i]? = some ⟨A,a⟩ ∧ Eval M ρ (up (i+1) x) (type A) := by
  induction f generalizing i with
  | nil => simp at hx
  | @cons Γ ρ y B b _ hy ih =>
    cases i with
    | zero =>
      simp at hx
      subst y
      exact ⟨B,b,rfl,weaken S hy _⟩
    | succ i =>
      obtain ⟨A,a,hi,ha⟩ := ih (i := i) hx
      rw [LiftT.upMore]
      exact ⟨A,a,hi,weaken S ha _⟩

open Judgment
def FormSound (M : Model κ) := ∀ {Γ h xs ys t u C E}, fragment.formation h →
  Form h xs t C → Form h ys u E →
  (∀ i : Fin (List.zipWith (Arg.compare Γ) xs ys).length,
    Sound M ((List.zipWith (Arg.compare Γ) xs ys)[i])) → Sound M (equal Γ t u C)

def ComputeSound (M : Model κ) := ∀ {Γ h xs t u C}, fragment.computation h →
  Compute h xs t u C → (∀ i : Fin xs.length, Sound M (Arg.check Γ xs[i])) →
  Sound M (equal Γ t u C)

theorem selfEq {Γ t C} (p : Sound M (has Γ t C)) : Sound M (equal Γ t t C) := by
  intro G ρ f
  obtain ⟨v,hv,hc⟩ := p ρ f
  exact ⟨v,hv,hv,hc⟩

theorem diagonal {Γ} {xs : List Arg} (d : ∀ i : Fin xs.length, Sound M (Arg.check Γ xs[i])) :
    ∀ i : Fin (List.zipWith (Arg.compare Γ) xs xs).length,
      Sound M ((List.zipWith (Arg.compare Γ) xs xs)[i]) := by
  intro i
  have h : i.val < xs.length := by simpa using i.isLt
  change Sound M (List.zipWith (Arg.compare Γ) xs xs)[i.val]
  rw [List.getElem_zipWith]
  exact selfEq (d ⟨i,h⟩)

theorem changeType {ρ : Env κ G} {v x y} (c : Classifies M ρ (some x) v)
    (e : ∃ w, Eval M ρ x w ∧ Eval M ρ y w ∧ Classifies M ρ none w) :
    Classifies M ρ (some y) v := by
  cases v with
  | type => contradiction
  | term A a =>
    obtain ⟨w,hx,hy,_⟩ := e
    cases deterministic (show Eval M ρ x (type A) from c) hx
    exact hy

theorem validate (S : Substitution M) (F : FormSound M) (C : ComputeSound M) : RulesHold M := by
  rintro j ⟨d⟩
  induction d with
  | empty => exact ⟨_,_,Generic.nil⟩
  | extend _ _ ih ia =>
    obtain ⟨G,ρ,g⟩ := ih
    obtain ⟨v,ha,hc⟩ := ia ρ (generic_fits S g)
    cases v with
    | term => contradiction
    | type A => exact ⟨_,_,Generic.cons g ha⟩
  | lookup _ h _ =>
    intro G ρ f
    obtain ⟨A,a,hi,ha⟩ := lookup S f h
    exact ⟨_,.var hi,ha⟩
  | form h t _ _ _ ih =>
    intro G ρ f
    obtain ⟨v,hv,_,hc⟩ := F h t t (diagonal ih) ρ f
    exact ⟨v,hv,hc⟩
  | reflexive _ ih => exact selfEq ih
  | symmetric _ ih =>
    intro G ρ f
    obtain ⟨v,hv,hw,hc⟩ := ih ρ f
    exact ⟨v,hw,hv,hc⟩
  | transitive _ _ ih ik =>
    intro G ρ f
    obtain ⟨v,hv,hw,hc⟩ := ih ρ f
    obtain ⟨w,hw',hz,_⟩ := ik ρ f
    cases deterministic hw hw'
    exact ⟨v,hv,hz,hc⟩
  | convert _ _ ih ik =>
    intro G ρ f
    obtain ⟨v,hv,hc⟩ := ih ρ f
    exact ⟨v,hv,changeType hc (ik ρ f)⟩
  | convertEq _ _ ih ik =>
    intro G ρ f
    obtain ⟨v,hv,hw,hc⟩ := ih ρ f
    exact ⟨v,hv,hw,changeType hc (ik ρ f)⟩
  | congr h t u _ _ _ _ _ _ _ _ ih => exact F h t u ih
  | compute h t _ _ _ ih => exact C h t ih
  | additional h => exact False.elim h

variable {Γ : Ctx} {ρ : Env κ G}

theorem fitsBind (S : Substitution M) (f : Fits M Γ ρ) {x A} (xA : Eval M ρ x (type A)) :
    Fits M (x :: Γ) (bind ρ A) :=
  .cons (f.rescale S _) (res_eval S xA _)

theorem tyData (f : Fits M Γ ρ) {x y} (p : Sound M (tyEq Γ x y)) :
    ∃ A, Eval M ρ x (type A) ∧ Eval M ρ y (type A) := by
  obtain ⟨v,hx,hy,hc⟩ := p ρ f
  cases v with
  | term => contradiction
  | type A => exact ⟨A,hx,hy⟩

theorem tmData (f : Fits M Γ ρ) {x A t u} (hx : Eval M ρ x (type A))
    (p : Sound M (tmEq Γ t u x)) :
    ∃ a, Eval M ρ t (term A a) ∧ Eval M ρ u (term A a) := by
  obtain ⟨v,ht,hu,hc⟩ := p ρ f
  cases v with
  | type => contradiction
  | term B b =>
    have eq : A = B := Val.type.inj (deterministic hx hc)
    subst B
    exact ⟨b,ht,hu⟩

theorem codeData (f : Fits M Γ ρ) {x y} (p : Sound M (tmEq Γ x y univ)) :
    ∃ X : Codes κ G, Eval M ρ x (term (Ty.U κ G) (M.code X)) ∧
      Eval M ρ y (term (Ty.U κ G) (M.code X)) := by
  obtain ⟨a,hx,hy⟩ := tmData f .univ p
  obtain ⟨X,rfl⟩ := M.code.surjective a
  exact ⟨X,hx,hy⟩

theorem instOne (S : Substitution M) {A : Ty κ G} {a : Tm A} {x y v}
    (hy : Eval M (bind ρ A) y v) (hx : Eval M ρ x (term A a)) :
    Eval M ρ (inst y [x]) (v.sub (arg a)) := by
  apply S _ hy
  apply acts_bind.mpr
  constructor
  · intro i B b hi
    change Eval _ _ (.var i) ((term B b).sub (𝟭 G))
    rw [val_id]
    exact .var hi
  · cases A <;> exact hx

theorem motiveFits (S : Substitution M) (f : Fits M Γ ρ) {x y A a}
    (hx : Eval M ρ x (type A)) (hy : Eval M ρ y (term A a)) :
    Fits M (ident (up 1 x) (up 1 y) (.var 0) :: x :: Γ) (M.motiveEnv ρ a) := by
  let r : A.ext ⥤ G := proj A.fam
  let s : GIdentity.Based a ⥤ A.ext := proj (GIdentity.paths a)
  exact .cons ((fitsBind S f hx).rescale S s)
    (.ident (res_eval S (weaken S (res_eval S hx r) ⟨_,generic A⟩) s)
      (res_eval S (weaken S (res_eval S hy r) ⟨_,generic A⟩) s) (.var rfl))

abbrev pathVal (M : Model κ) {A : Ty κ G} (a b : Tm A)
    (p : Section (GIdentity.identity a b)) :=
  term (M.path A a b).ty ((M.path A a b).terms p)

theorem termCongr {A B : Ty κ G} {a : Tm A} {b : Tm B} (e : A = B ∧ HEq a b) : term A a = term B b := (Val.term.injEq _ _ _ _).mpr e

theorem path_stable {A : Ty κ G} (a b : Tm A)
    (p : Section (GIdentity.identity a b)) (r : H ⥤ G) :
    (pathVal (model h) a b p).sub r =
      pathVal (model h) (pull a r) (pull b r) (by cases A <;> exact restrict p r) := by
  cases A with
  | big => rfl
  | small X =>
    apply termCongr
    exact ⟨congrArg (Ty.small (κ := κ)) (code_restrict (idLabel h X a b) r).symm,
      (normal_restrict (idLabel h X a b) r p).symm⟩

theorem motiveHead {A : Ty κ G} (a b : Tm A) (p : Section (GIdentity.identity a b))
    (ρ : Env κ G) :
    ∃ B q, ((model h).motiveEnv ρ a)[0]? = some ⟨B,q⟩ ∧
      (term B q).sub (GIdentity.atPath a b p) = pathVal (model h) a b p := by
  refine ⟨_,_,rfl,?_⟩
  cases A with
  | big => rfl
  | small X =>
    let r : extend (El X) ⥤ G := proj (El X)
    let s : GIdentity.Based a ⥤ extend (El X) := proj (GIdentity.paths a)
    exact path_stable (h := h) (A := Ty.small (κ := κ) (s ⋙ r ⋙ X))
      (restrict (restrict a r) s) (restrict (GIdentity.variableTerm (El X)) s)
      (GIdentity.variableTerm (GIdentity.paths a)) (GIdentity.atPath a b p)

theorem instTwo (S : Substitution (model h)) {A : Ty κ G} {a b : Tm A}
    {p : Section (GIdentity.identity a b)} {x y z v}
    (hd : Eval (model h) ((model h).motiveEnv ρ a) z v)
    (hb : Eval (model h) ρ y (term A b))
    (hp : Eval (model h) ρ x (pathVal (model h) a b p)) :
    Eval (model h) ρ (inst z [x,y]) (v.sub (GIdentity.atPath a b p)) := by
  apply S _ hd
  intro i B q hi
  cases i with
  | zero =>
    obtain ⟨C,c,hc,eq⟩ := motiveHead (h := h) a b p ρ
    rw [hc] at hi
    cases hi
    rw [eq]
    exact hp
  | succ i =>
    let s : GIdentity.Based a ⥤ A.ext := proj (GIdentity.paths a)
    have w : Acts (model h) (bind ρ A) ρ (arg b) (env 0 [y]) := by
      refine acts_bind.mpr ⟨?_,?_⟩
      · intro j D d hj
        change Eval _ _ (.var j) ((term D d).sub (𝟭 G))
        rw [val_id]
        exact .var hj
      · cases A <;> exact hb
    have ht : Acts (model h) (res (bind ρ A) s) ρ (GIdentity.atPath a b p) (env 0 [y]) := by
      rw [acts_iff,res_comp]
      exact acts_iff.mp w
    exact ht i B q hi

set_option maxHeartbeats 6000000 in
theorem forms (S : Substitution (model h)) : FormSound (model h) := by
  intro Γ hd xs ys t u C E ok l r args
  cases l <;> try contradiction
  case univ =>
    cases r
    intro G ρ f
    exact ⟨_,.univ,.univ,trivial⟩
  case el =>
    cases r
    intro G ρ f
    obtain ⟨X,lX,rX⟩ := codeData f (args ⟨0,by simp⟩)
    exact ⟨_,.el lX,.el rX,trivial⟩
  case pi =>
    cases r
    intro G ρ f
    obtain ⟨A,lA,rA⟩ := tyData f (args ⟨0,by simp⟩)
    obtain ⟨B,lB,rB⟩ := tyData (fitsBind S f lA) (args ⟨1,by simp⟩)
    exact ⟨_,.pi lA lB,.pi rA rB,trivial⟩
  case sigma =>
    cases r
    intro G ρ f
    obtain ⟨A,lA,rA⟩ := tyData f (args ⟨0,by simp⟩)
    obtain ⟨B,lB,rB⟩ := tyData (fitsBind S f lA) (args ⟨1,by simp⟩)
    exact ⟨_,.sigma lA lB,.sigma rA rB,trivial⟩
  case lam =>
    cases r
    intro G ρ f
    obtain ⟨A,lA,rA⟩ := tyData f (args ⟨0,by simp⟩)
    obtain ⟨B,lB,rB⟩ := tyData (fitsBind S f lA) (args ⟨1,by simp⟩)
    obtain ⟨w,lw,rw⟩ := tmData (fitsBind S f lA) lB (args ⟨2,by simp⟩)
    exact ⟨_,.lam lA lB lw,.lam rA rB rw,Eval.pi lA lB⟩
  case app =>
    cases r
    intro G ρ f
    obtain ⟨A,lA,rA⟩ := tyData f (args ⟨0,by simp⟩)
    obtain ⟨B,lB,rB⟩ := tyData (fitsBind S f lA) (args ⟨1,by simp⟩)
    obtain ⟨fn,lf,rf⟩ := tmData f (.pi lA lB) (args ⟨2,by simp⟩)
    obtain ⟨a,la,ra⟩ := tmData f lA (args ⟨3,by simp⟩)
    exact ⟨_,.app lA lB lf la,.app rA rB rf ra,instOne S lB la⟩
  case pair =>
    cases r
    intro G ρ f
    obtain ⟨A,lA,rA⟩ := tyData f (args ⟨0,by simp⟩)
    obtain ⟨B,lB,rB⟩ := tyData (fitsBind S f lA) (args ⟨1,by simp⟩)
    obtain ⟨a,la,ra⟩ := tmData f lA (args ⟨2,by simp⟩)
    obtain ⟨c,lc,rc⟩ := tmData f (instOne S lB la) (args ⟨3,by simp⟩)
    exact ⟨_,.pair lA lB la lc,.pair rA rB ra rc,Eval.sigma lA lB⟩
  case fst =>
    cases r
    intro G ρ f
    obtain ⟨A,lA,rA⟩ := tyData f (args ⟨0,by simp⟩)
    obtain ⟨B,lB,rB⟩ := tyData (fitsBind S f lA) (args ⟨1,by simp⟩)
    obtain ⟨p,lp,rp⟩ := tmData f (.sigma lA lB) (args ⟨2,by simp⟩)
    exact ⟨_,.fst lA lB lp,.fst rA rB rp,lA⟩
  case snd =>
    cases r
    intro G ρ f
    obtain ⟨A,lA,rA⟩ := tyData f (args ⟨0,by simp⟩)
    obtain ⟨B,lB,rB⟩ := tyData (fitsBind S f lA) (args ⟨1,by simp⟩)
    obtain ⟨p,lp,rp⟩ := tmData f (.sigma lA lB) (args ⟨2,by simp⟩)
    exact ⟨_,.snd lA lB lp,.snd rA rB rp,instOne S lB (.fst lA lB lp)⟩
  case ident =>
    cases r
    intro G ρ f
    obtain ⟨A,lA,rA⟩ := tyData f (args ⟨0,by simp⟩)
    obtain ⟨a,la,ra⟩ := tmData f lA (args ⟨1,by simp⟩)
    obtain ⟨b,lb,rb⟩ := tmData f lA (args ⟨2,by simp⟩)
    exact ⟨_,.ident lA la lb,.ident rA ra rb,trivial⟩
  case refl =>
    cases r
    intro G ρ f
    obtain ⟨A,lA,rA⟩ := tyData f (args ⟨0,by simp⟩)
    obtain ⟨a,la,ra⟩ := tmData f lA (args ⟨1,by simp⟩)
    exact ⟨_,.refl lA la,.refl rA ra,Eval.ident lA la la⟩
  case based =>
    cases r
    intro G ρ f
    obtain ⟨A,lA,rA⟩ := tyData f (args ⟨0,by simp⟩)
    obtain ⟨a,la,ra⟩ := tmData f lA (args ⟨1,by simp⟩)
    obtain ⟨D,lD,rD⟩ := tyData (motiveFits S f lA la) (args ⟨2,by simp⟩)
    obtain ⟨d,ld,rd⟩ := tmData f (instTwo S lD la (p := GIdentity.reflTerm a) (.refl lA la)) (args ⟨3,by simp⟩)
    obtain ⟨b,lb,rb⟩ := tmData f lA (args ⟨4,by simp⟩)
    obtain ⟨q,lq,rq⟩ := tmData f (.ident lA la lb) (args ⟨5,by simp⟩)
    exact ⟨_,.based lA la lD ld lb lq,.based rA ra rD rd rb rq,instTwo S lD lb (p := ((model h).path A a b).terms.symm q) (by unfold pathVal; rw [Equiv.apply_symm_apply]; exact lq)⟩
  case cPi =>
    cases r
    intro G ρ f
    obtain ⟨X,lX,rX⟩ := codeData f (args ⟨0,by simp⟩)
    obtain ⟨Y,lY,rY⟩ := codeData (fitsBind S f (.el lX)) (args ⟨1,by simp⟩)
    exact ⟨_,.cPi lX lY,.cPi rX rY,Eval.univ⟩
  case cSigma =>
    cases r
    intro G ρ f
    obtain ⟨X,lX,rX⟩ := codeData f (args ⟨0,by simp⟩)
    obtain ⟨Y,lY,rY⟩ := codeData (fitsBind S f (.el lX)) (args ⟨1,by simp⟩)
    exact ⟨_,.cSigma lX lY,.cSigma rX rY,Eval.univ⟩
  case cId =>
    cases r
    intro G ρ f
    obtain ⟨X,lX,rX⟩ := codeData f (args ⟨0,by simp⟩)
    obtain ⟨i,li,ri⟩ := tmData f (.el lX) (args ⟨1,by simp⟩)
    obtain ⟨j,lj,rj⟩ := tmData f (.el lX) (args ⟨2,by simp⟩)
    exact ⟨_,.cId lX li lj,.cId rX ri rj,Eval.univ⟩

def along (A : Ty κ G) (r : H ⥤ G) : (A.sub r).ext ⥤ A.ext := by
  cases A with
  | big F => exact GProducts.Along F r
  | small X => exact GProducts.Along (El X) r

abbrev piTy (M : Model κ) (A : Ty κ G) (B : A.Dep) := (M.prod A B).ty
abbrev sumTy (M : Model κ) (A : Ty κ G) (B : A.Dep) := (M.sum A B).ty

theorem normalizeAuxCode {F : Family G} (L : Labels κ F) (r : H ⥤ G) {D : Family H} (N : Labels κ D) (e : D = reindex F r) (d : N ≍ pullLabel L r) : codes N = r ⋙ codes L := by
  subst D
  rw [eq_of_heq d]
  exact code_restrict L r

theorem cp_sub (h : κ.IsInaccessible) (X : Codes κ G) (Y : Dep X) (r : H ⥤ G) :
    (model h).cp (r ⋙ X) (sub X Y r) = r ⋙ (model h).cp X Y := by
  have e := GProducts.product_reindex r (El Y)
  have d : productLabels h (r ⋙ X) (sub X Y r) ≍ pullLabel (productLabels h X Y) r :=
    labels_heq _ e fun x =>
      depCongr (fun D : Vertical (X.obj (r.obj x)) => piLabel D h) (vertical_sub X Y r x)
  exact ((normalizeAuxCode _ _ _ e d))

theorem cs_sub (h : κ.IsInaccessible) (X : Codes κ G) (Y : Dep X) (r : H ⥤ G) :
    (model h).cs (r ⋙ X) (sub X Y r) = r ⋙ (model h).cs X Y := by
  have e := GSums.stable (El X) (El Y) r
  have d : sigmaLabels h (r ⋙ X) (sub X Y r) ≍ pullLabel (sigmaLabels h X Y) r :=
    labels_heq _ e fun x =>
      depCongr (fun D : Vertical (X.obj (r.obj x)) => sumLabel D h) (vertical_sub X Y r x)
  exact ((normalizeAuxCode _ _ _ e d))

variable {A : Ty κ G} {B : A.Dep}

theorem pi_sub (h : κ.IsInaccessible) (A : Ty κ G) (B : A.Dep) (r : H ⥤ G) :
    piTy (model h) (A.sub r) (B.sub (along A r)) = (piTy (model h) A B).sub r := by
  cases A <;> cases B
  · rename_i X Y; exact congrArg Ty.big (GProducts.product_reindex (A := X) r Y)
  · rename_i X Y; exact congrArg Ty.big (GProducts.product_reindex (A := X) r (El Y))
  · rename_i X Y; exact congrArg Ty.big (GProducts.product_reindex (A := (El X)) r Y)
  · rename_i X Y; exact congrArg Ty.small (cp_sub h X Y r)

theorem sum_sub (h : κ.IsInaccessible) (A : Ty κ G) (B : A.Dep) (r : H ⥤ G) :
    sumTy (model h) (A.sub r) (B.sub (along A r)) = (sumTy (model h) A B).sub r := by
  cases A <;> cases B
  · rename_i X Y; exact congrArg Ty.big (GSums.stable X Y r)
  · rename_i X Y; exact congrArg Ty.big (GSums.stable X (El Y) r)
  · rename_i X Y; exact congrArg Ty.big (GSums.stable (El X) Y r)
  · rename_i X Y; exact congrArg Ty.small (cs_sub h X Y r)

theorem curry_sub (h : κ.IsInaccessible) (A : Ty κ G) (B : A.Dep) (w : Tm B) (r : H ⥤ G) :
    term _ ((model h).curry (A.sub r) (B.sub (along A r)) (pull w (along A r))) =
    (term _ ((model h).curry A B w)).sub r := by
  apply termCongr
  refine ⟨pi_sub h A B r,?_⟩
  cases A <;> cases B
  · rename_i X Y; exact GProducts.abstract_reindex (A := X) (B := Y) r w
  · rename_i X Y; exact GProducts.abstract_reindex (A := X) (B := (El Y)) r w
  · rename_i X Y; exact GProducts.abstract_reindex (A := (El X)) (B := Y) r w
  · rename_i X Y; exact abstraction_sub h X Y r w

theorem pair_sub (h : κ.IsInaccessible) (A : Ty κ G) (B : A.Dep)
    (p : GSums.Pairs A.fam B.fam) (r : H ⥤ G) :
    term _ ((model h).pairs (A.sub r) (B.sub (along A r))
      ⟨pull (A := A) p.1 r,by cases A <;> cases B <;> exact restrict p.2 r⟩) =
    (term _ ((model h).pairs A B p)).sub r := by
  apply termCongr
  refine ⟨sum_sub h A B r,?_⟩
  cases A <;> cases B
  · rename_i X Y; exact GSums.packStable X Y r p
  · rename_i X Y; exact GSums.packStable X (El Y) r p
  · rename_i X Y; exact GSums.packStable (El X) Y r p
  · rename_i X Y; exact pairing_sub h X Y r p

theorem val_comp (v : Val κ G) (r : H ⥤ G) (s : K ⥤ H) :
    (v.sub r).sub s = v.sub (s ⋙ r) := by
  cases v with
  | type A => cases A <;> rfl
  | term A a => cases A <;> rfl

def Stable (M : Model κ) (ρ : Env κ G) (x : Expr) (v : Val κ G) :=
  ∀ {H : Context.{u+1}} (r : H ⥤ G) (l : Env κ H),
    Eval M (l ++ res ρ r) (up l.length x) (v.sub r)

def Strong (M : Model κ) (ρ : Env κ G) (δ : Env κ H) (r : H ⥤ G) (σ : Nat → Expr) :=
  ∀ i A a, ρ[i]? = some ⟨A,a⟩ → Stable M δ (σ i) ((term A a).sub r)

theorem Stable.eval {x v} (d : Stable M ρ x v) : Eval M ρ x v := by
  simpa only [List.nil_append,List.length_nil,LiftT.upZero,val_id,res_id] using d (𝟭 G) []

theorem stableVar {i A a} (e : ρ[i]? = some ⟨A,a⟩) :
    Stable M ρ (.var i) (term A a) := by
  intro H r l
  apply Eval.var
  change (l ++ res ρ r)[i+l.length]? = _
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
  simp [res,e]

theorem Stable.step {x v} (d : Stable M ρ x v) (s : H ⥤ G) (p : Σ A : Ty κ H, Tm A) :
    Stable M (p :: res ρ s) (up 1 x) (v.sub s) := by
  intro K t l
  have h := d (t ⋙ s) (l ++ [⟨_,pull p.2 t⟩])
  rw [List.append_assoc,List.length_append,List.length_singleton] at h
  have hx : up l.length (up 1 x) = up (l.length+1) x := by
    unfold up
    rw [LiftT.rr]
    congr 1
    funext i
    omega
  rw [hx,val_comp]
  change Eval _ (l ++ (_ :: res (res ρ s) t)) _ _
  rw [res_comp]
  exact h

variable {δ : Env κ H} {r : H ⥤ G} {σ : Nat → Expr}

def pathAlong {A : Ty κ G} (a : Tm A) (r : H ⥤ G) :
    GIdentity.Based (pull a r) ⥤ GIdentity.Based a := by
  cases A <;> exact GIdentity.baseLift a r

theorem Strong.extend {G' H' : Context.{u+1}} (d : Strong M ρ δ r σ)
    (s : G' ⥤ G) (t : H' ⥤ H) (u : H' ⥤ G') (e : u ⋙ s = t ⋙ r)
    (p : Σ C : Ty κ G', Tm C) (q : Σ C : Ty κ H', Tm C)
    (hp : (term p.1 p.2).sub u = term q.1 q.2) :
    Strong M (p :: res ρ s) (q :: res δ t) u (liftSub σ) := by
  rintro (_|i) B b hi
  · change some p = some _ at hi
    cases p
    cases hi
    rw [hp]
    exact stableVar rfl
  · change (res ρ s)[i]? = _ at hi
    rw [res,List.getElem?_map] at hi
    obtain ⟨⟨C,c⟩,hc,hcb⟩ := Option.map_eq_some_iff.mp hi
    cases hcb
    change Stable _ _ _ (((term C c).sub s).sub u)
    rw [val_comp,e,← val_comp]
    exact Stable.step (d i C c hc) t q

theorem Strong.lift (d : Strong M ρ δ r σ) (A : Ty κ G) :
    Strong M (bind ρ A) (bind δ (A.sub r)) (along A r) (liftSub σ) := by
  apply d.extend <;> cases A <;> rfl

theorem Strong.motive (d : Strong (model h) ρ δ r σ) {A : Ty κ G} (a : Tm A) :
    Strong (model h) ((model h).motiveEnv ρ a) ((model h).motiveEnv δ (pull a r))
      (pathAlong a r) (liftSub (liftSub σ)) := by
  apply (d.lift A).extend
  · cases A <;> rfl
  · cases A with
    | big => rfl
    | small X =>
      let s : GContext.extend (El X) ⥤ G := proj (El X)
      let t : GIdentity.Based a ⥤ GContext.extend (El X) := proj (GIdentity.paths a)
      exact path_stable (h := h) (A := Ty.small (κ := κ) (t ⋙ s ⋙ X))
        (restrict (restrict a s) t) (restrict (GIdentity.variableTerm (El X)) t)
        (GIdentity.variableTerm (GIdentity.paths a)) (GIdentity.baseLift a r)

theorem retag_untag (A : Ty κ G) (r : H ⥤ G) (w : Tm (A.sub r)) :
    retag A r (untag A r w) = w := by cases A <;> rfl

theorem untag_retag (A : Ty κ G) (r : H ⥤ G) (w : Section (reindex A.fam r)) :
    untag A r (retag A r w) = w := by cases A <;> rfl

def pairPull (A : Ty κ G) (B : A.Dep) (r : H ⥤ G) (p : GSums.Pairs A.fam B.fam) :
    GSums.Pairs (A.sub r).fam (B.sub (along A r)).fam :=
  ⟨pull (A := A) p.1 r,by cases A <;> cases B <;> exact restrict p.2 r⟩

abbrev sndVal (A : Ty κ G) (B : A.Dep) (p : GSums.Pairs A.fam B.fam) :=
  term _ (retag B (arg (A := A) p.1) p.2)

theorem snd_sub (A : Ty κ G) (B : A.Dep) (p : GSums.Pairs A.fam B.fam) (r : H ⥤ G) :
    sndVal (A.sub r) (B.sub (along A r)) (pairPull A B r p) = (sndVal A B p).sub r := by
  cases A <;> cases B <;> rfl

theorem arg_sub (A : Ty κ G) (B : A.Dep) (a : Tm A) (w : Tm B) (r : H ⥤ G) :
    term _ (pull (pull w (along A r)) (arg (pull a r))) =
      (term _ (pull w (arg a))).sub r := by
  cases A <;> cases B <;> rfl

theorem piApp {x y t v} (hx : Eval M ρ x (type A)) (hy : Eval M (bind ρ A) y (type B))
    {w : Tm B} {a : Tm A} (ht : Eval M ρ t (term _ (M.curry A B w)))
    (hv : Eval M ρ v (term A a)) :
    Eval M ρ (app x y t v) (term _ (pull w (arg a))) := by
  simpa only [Equiv.symm_apply_apply] using Eval.app hx hy ht hv

theorem pairIntro {x y v w} (hx : Eval M ρ x (type A)) (hy : Eval M (bind ρ A) y (type B))
    (p : GSums.Pairs A.fam B.fam) (hv : Eval M ρ v (term A p.1)) (hw : Eval M ρ w (sndVal A B p)) :
    Eval M ρ (Syntax.pair x y v w) (term _ (M.pairs A B p)) := by
  simpa only [untag_retag] using Eval.pair hx hy hv hw

theorem pairElim {x y v} (hx : Eval M ρ x (type A)) (hy : Eval M (bind ρ A) y (type B))
    (p : GSums.Pairs A.fam B.fam) (hv : Eval M ρ v (term _ (M.pairs A B p))) :
    Eval M ρ (fst x y v) (term A p.1) ∧ Eval M ρ (snd x y v) (sndVal A B p) := by
  constructor
  · simpa only [Equiv.symm_apply_apply] using Eval.fst hx hy hv
  · have e : Eval M ρ (snd x y v) (sndVal A B ((M.pairs A B).symm (M.pairs A B p))) :=
      Eval.snd hx hy hv
    rw [Equiv.symm_apply_apply] at e
    exact e

def jVal {A : Ty κ G} (a : Tm A) (D : Ty κ (GIdentity.Based a))
    (d : Tm (D.sub (GIdentity.incl a))) (b : Tm A) (q : Section (GIdentity.identity a b)) :=
  term _ (retag D (GIdentity.atPath a b q) (GIdentity.J a D.fam (untag D (GIdentity.incl a) d) b q))

theorem basedIntro {x v y t w u'} {a b : Tm A} {D : Ty κ (GIdentity.Based a)}
    {d : Tm (D.sub (GIdentity.incl a))} {q : Section (GIdentity.identity a b)}
    (hx : Eval M ρ x (type A)) (ha : Eval M ρ v (term A a))
    (hy : Eval M (M.motiveEnv ρ a) y (type D))
    (hd : Eval M ρ t (term _ d)) (hb : Eval M ρ w (term A b))
    (hq : Eval M ρ u' (pathVal M a b q)) :
    Eval M ρ (based x v y t w u') (jVal a D d b q) := by
  have e : Eval M ρ (based x v y t w u') (jVal a D d b
      ((M.path A a b).terms.symm ((M.path A a b).terms q))) := Eval.based hx ha hy hd hb hq
  rw [Equiv.symm_apply_apply] at e
  exact e

theorem jSub {A : Ty κ G} {a b : Tm A} (D : Ty κ (GIdentity.Based a))
    (d : Tm (D.sub (GIdentity.incl a))) (q : Section (GIdentity.identity a b)) (r : H ⥤ G) :
    (jVal a D d b q).sub r =
    jVal (pull a r) (D.sub (pathAlong a r)) (by cases A <;> cases D <;> exact pull d r)
      (pull b r) (by cases A <;> exact restrict q r) := by
  have e := (GIdentity.substitution r a b).2.2.2.2 D.fam (untag D (GIdentity.incl a) d) |>.2 q
  cases A <;> cases D <;> apply termCongr <;> exact ⟨rfl,heq_of_eq e⟩

theorem stableEval {x v} (d : Eval (model h) ρ x v)
    (z : Strong (model h) ρ δ r σ) : Eval (model h) δ (subst σ x) (v.sub r) := by
  induction d generalizing H σ with
  | var e => exact Stable.eval (z _ _ _ e)
  | univ => exact .univ
  | el _ ih => exact .el (ih z)
  | @pi G ρ x y A B _ _ i j =>
    change Eval _ _ _ (type ((piTy _ A B).sub r))
    rw [← pi_sub]
    exact .pi (i z) (j (z.lift A))
  | @sigma G ρ x y A B _ _ i j =>
    change Eval _ _ _ (type ((sumTy _ A B).sub r))
    rw [← sum_sub]
    exact .sigma (i z) (j (z.lift A))
  | @lam G ρ x y t A B b _ _ _ i j k =>
    rw [← curry_sub]
    exact .lam (i z) (j (z.lift A)) (k (z.lift A))
  | @app G ρ x y t v A B f a _ _ _ _ i j k l =>
    obtain ⟨w,rfl⟩ := ((model h).curry A B).surjective f
    have k' := k z
    rw [← curry_sub] at k'
    simp only [Equiv.symm_apply_apply]
    rw [← arg_sub]
    exact piApp (i z) (j (z.lift A)) k' (l z)
  | @pair G ρ x y v w A B a b _ _ _ _ i j k l =>
    let p : GSums.Pairs A.fam B.fam := ⟨a,untag B (arg a) b⟩
    rw [← pair_sub]
    refine pairIntro (i z) (j (z.lift A)) (pairPull A B r p) (k z) ?_
    rw [snd_sub]
    simpa only [sndVal,p,retag_untag] using l z
  | @fst G ρ x y v A B p _ _ _ i j k =>
    obtain ⟨q,rfl⟩ := ((model h).pairs A B).surjective p
    have k' := k z
    rw [← pair_sub] at k'
    simp only [Equiv.symm_apply_apply]
    exact (pairElim (i z) (j (z.lift A)) (pairPull A B r q) k').1
  | @snd G ρ x y v A B p _ _ _ i j k =>
    obtain ⟨q,rfl⟩ := ((model h).pairs A B).surjective p
    have k' := k z
    rw [← pair_sub] at k'
    change Eval _ _ _ ((sndVal A B (((model h).pairs A B).symm ((model h).pairs A B q))).sub r)
    rw [Equiv.symm_apply_apply]
    exact (snd_sub A B q r) ▸ (pairElim (i z) (j (z.lift A)) (pairPull A B r q) k').2
  | @ident G ρ x v w A a b _ _ _ i j k =>
    have e : ((model h).path A a b).ty.sub r =
        ((model h).path (A.sub r) (pull a r) (pull b r)).ty := by
      cases A with
      | big => rfl
      | small X => exact congrArg Ty.small (code_restrict (idLabel h X a b) r).symm
    change Eval _ _ _ (type (((model h).path A a b).ty.sub r))
    exact e.symm ▸ Eval.ident (i z) (j z) (k z)
  | @refl G ρ x v A a _ _ i j =>
    refine (path_stable (h := h) a a (GIdentity.reflTerm a) r).symm ▸ ?_
    cases A <;> exact .refl (i z) (j z)
  | @cPi G ρ x y X Y _ _ i j =>
    have e := Eval.cPi (X := r ⋙ X) (Y := sub X Y r) (i z) (j (z.lift (.small X)))
    rw [cp_sub] at e
    exact e
  | @cSigma G ρ x y X Y _ _ i j =>
    have e := Eval.cSigma (X := r ⋙ X) (Y := sub X Y r) (i z) (j (z.lift (.small X)))
    rw [cs_sub] at e
    exact e
  | @cId G ρ x v w X a b _ _ _ i j k =>
    have e := Eval.cId (X := r ⋙ X) (a := restrict a r) (b := restrict b r) (i z) (j z) (k z)
    have eq : (model h).ci (r ⋙ X) (restrict a r) (restrict b r) = r ⋙ (model h).ci X a b :=
      code_restrict (idLabel h X a b) r
    rw [eq] at e
    exact e
  | @based G ρ x v y t w u' A a b D d p _ _ _ _ _ _ i j k l m n =>
    obtain ⟨q,rfl⟩ := ((model h).path A a b).terms.surjective p
    change Eval _ _ _ ((jVal a D d b (((model h).path A a b).terms.symm
      (((model h).path A a b).terms q))).sub r)
    rw [Equiv.symm_apply_apply,jSub]
    have en := n z
    change Eval _ _ _ ((pathVal (model h) a b q).sub r) at en
    rw [path_stable] at en
    refine basedIntro (i z) (j z) (k (z.motive (h := h) a)) ?_ (m z) ?_
    cases A <;> cases D <;> exact l z
    cases A <;> exact en

theorem allStable {x v} (d : Eval (model h) ρ x v) : Stable (model h) ρ x v := by
  intro H s l
  rw [← LiftT.envNil]
  apply stableEval (h := h) d
  intro i C c hi
  apply stableVar
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
  simp [res,hi]

theorem substitution (h : κ.IsInaccessible) : Substitution (model h) := by
  intro G H ρ δ r σ e v d p
  apply stableEval (h := h) p
  intro i A a hi
  exact allStable (h := h) (d _ _ _ hi)

theorem etaBody {x y t} {w : Tm B}
    (hx : Eval (model h) ρ x (type A)) (hy : Eval (model h) (bind ρ A) y (type B))
    (ht : Eval (model h) ρ t (term _ ((model h).curry A B w))) :
    Eval (model h) (bind ρ A) (app (up 1 x) (under 1 1 y) (up 1 t) (.var 0)) (term B w) := by
  let r : A.ext ⥤ G := proj A.fam
  let σ := fun i => Expr.var (i+1)
  have z : Strong (model h) ρ (bind ρ A) r σ := by
    intro i C c hi
    apply stableVar
    change (res ρ r)[i]? = _
    simp [res,hi]
  have hs : subst (liftSub σ) y = under 1 1 y := by
    have e := LiftT.rs (liftRen (· + 1)) Expr.var y
    rw [LiftT.varSub] at e
    unfold under
    refine Eq.trans ?_ e.symm
    apply congrArg (fun f => subst f y)
    funext i
    cases i <;> rfl
  have u := stableEval (h := h) hx z
  have v := stableEval (h := h) hy (z.lift A)
  have k := stableEval (h := h) ht z
  rw [hs] at v
  unfold σ at k u
  rw [LiftT.shiftVar] at u
  rw [LiftT.shiftVar,← curry_sub] at k
  have e := piApp u v k (Eval.var (i := 0) (a := generic A) rfl)
  have eq : term _ (pull (pull w (along A r)) (arg (generic A))) = term B w := by
    cases A <;> cases B <;> rfl
  rw [eq] at e
  exact e

theorem computations (h : κ.IsInaccessible) : ComputeSound (model h) := by
  have S : Substitution (model h) := substitution h
  intro Γ hd xs t u C ok l args
  cases l <;> try contradiction
  case beta =>
    intro G ρ f
    obtain ⟨A,lA,_⟩ := tyData f (selfEq (args ⟨0,by simp⟩))
    obtain ⟨B,lB,_⟩ := tyData (fitsBind S f lA) (selfEq (args ⟨1,by simp⟩))
    obtain ⟨w,lw,_⟩ := tmData (fitsBind S f lA) lB (selfEq (args ⟨2,by simp⟩))
    obtain ⟨a,la,_⟩ := tmData f lA (selfEq (args ⟨3,by simp⟩))
    exact ⟨_,piApp lA lB (.lam lA lB lw) la,instOne S lw la,instOne S lB la⟩
  case eta =>
    intro G ρ f
    obtain ⟨A,lA,_⟩ := tyData f (selfEq (args ⟨0,by simp⟩))
    obtain ⟨B,lB,_⟩ := tyData (fitsBind S f lA) (selfEq (args ⟨1,by simp⟩))
    obtain ⟨fn,lf,_⟩ := tmData f (.pi lA lB) (selfEq (args ⟨2,by simp⟩))
    obtain ⟨w,rfl⟩ := ((model h).curry A B).surjective fn
    exact ⟨_,.lam lA lB (etaBody (h := h) lA lB lf),lf,Eval.pi lA lB⟩
  case first =>
    intro G ρ f
    obtain ⟨A,lA,_⟩ := tyData f (selfEq (args ⟨0,by simp⟩))
    obtain ⟨B,lB,_⟩ := tyData (fitsBind S f lA) (selfEq (args ⟨1,by simp⟩))
    obtain ⟨a,la,_⟩ := tmData f lA (selfEq (args ⟨2,by simp⟩))
    obtain ⟨c,lc,_⟩ := tmData f (instOne S lB la) (selfEq (args ⟨3,by simp⟩))
    let p : GSums.Pairs A.fam B.fam := ⟨a,untag B (arg a) c⟩
    have ep := Eval.pair lA lB la lc
    have e := pairElim lA lB p ep
    exact ⟨_,e.1,la,lA⟩
  case second =>
    intro G ρ f
    obtain ⟨A,lA,_⟩ := tyData f (selfEq (args ⟨0,by simp⟩))
    obtain ⟨B,lB,_⟩ := tyData (fitsBind S f lA) (selfEq (args ⟨1,by simp⟩))
    obtain ⟨a,la,_⟩ := tmData f lA (selfEq (args ⟨2,by simp⟩))
    obtain ⟨c,lc,_⟩ := tmData f (instOne S lB la) (selfEq (args ⟨3,by simp⟩))
    let p : GSums.Pairs A.fam B.fam := ⟨a,untag B (arg a) c⟩
    have ep := Eval.pair lA lB la lc
    have e := pairElim lA lB p ep
    have e' := e.2
    simp only [sndVal,p,retag_untag] at e'
    exact ⟨_,e',lc,instOne S lB la⟩
  case pairEta =>
    intro G ρ f
    obtain ⟨A,lA,_⟩ := tyData f (selfEq (args ⟨0,by simp⟩))
    obtain ⟨B,lB,_⟩ := tyData (fitsBind S f lA) (selfEq (args ⟨1,by simp⟩))
    obtain ⟨p,lp,_⟩ := tmData f (.sigma lA lB) (selfEq (args ⟨2,by simp⟩))
    obtain ⟨q,rfl⟩ := ((model h).pairs A B).surjective p
    obtain ⟨e₁,e₂⟩ := pairElim lA lB q lp
    exact ⟨_,pairIntro lA lB q e₁ e₂,lp,Eval.sigma lA lB⟩
  case basedRefl =>
    intro G ρ f
    obtain ⟨A,lA,_⟩ := tyData f (selfEq (args ⟨0,by simp⟩))
    obtain ⟨a,la,_⟩ := tmData f lA (selfEq (args ⟨1,by simp⟩))
    obtain ⟨D,lD,_⟩ := tyData (motiveFits S f lA la) (selfEq (args ⟨2,by simp⟩))
    obtain ⟨d,ld,_⟩ := tmData f (instTwo S lD la (p := GIdentity.reflTerm a) (.refl lA la)) (selfEq (args ⟨3,by simp⟩))
    have e := basedIntro lA la lD ld la (q := GIdentity.reflTerm a) (.refl lA la)
    unfold jVal at e
    rw [GIdentity.computation] at e
    change Eval _ _ _ (term _ (retag D (GIdentity.incl a) (untag D (GIdentity.incl a) d))) at e
    rw [retag_untag] at e
    exact ⟨_,e,ld,instTwo S lD la (p := GIdentity.reflTerm a) (.refl lA la)⟩
  case cPi =>
    intro G ρ f
    obtain ⟨X,lX,_⟩ := codeData f (selfEq (args ⟨0,by simp⟩))
    obtain ⟨Y,lY,_⟩ := codeData (fitsBind S f (.el lX)) (selfEq (args ⟨1,by simp⟩))
    have e := Eval.pi (.el lX) (.el lY)
    rw [(model h).dp] at e
    exact ⟨_,.el (.cPi lX lY),e,trivial⟩
  case cSigma =>
    intro G ρ f
    obtain ⟨X,lX,_⟩ := codeData f (selfEq (args ⟨0,by simp⟩))
    obtain ⟨Y,lY,_⟩ := codeData (fitsBind S f (.el lX)) (selfEq (args ⟨1,by simp⟩))
    have e := Eval.sigma (.el lX) (.el lY)
    rw [(model h).ds] at e
    exact ⟨_,.el (.cSigma lX lY),e,trivial⟩
  case cId =>
    intro G ρ f
    obtain ⟨X,lX,_⟩ := codeData f (selfEq (args ⟨0,by simp⟩))
    obtain ⟨i,li,_⟩ := tmData f (.el lX) (selfEq (args ⟨1,by simp⟩))
    obtain ⟨j,lj,_⟩ := tmData f (.el lX) (selfEq (args ⟨2,by simp⟩))
    have e := Eval.ident (.el lX) li lj
    rw [(model h).di] at e
    exact ⟨_,.el (.cId lX li lj),e,trivial⟩

theorem soundness : Expected.soundness.{u} := by
  intro κ h
  have S : Substitution (model h) := substitution h
  exact ⟨model h,assemble S (validate S (forms (h := h) S) (computations h))⟩

end
end PC2D1.FND04.GInterpret
