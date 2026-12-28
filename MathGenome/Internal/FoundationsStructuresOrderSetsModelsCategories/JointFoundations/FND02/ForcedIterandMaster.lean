import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LiftMaster
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ForcedIterandMaster

universe w u
namespace JointFoundations.FND02.ForcedIterandMaster
open Core Core.Forcing Core.Names Core.ForcingSyntax Core.TwoStep
open Specs.JointFoundations.FND02.MasterSuccessor
open Specs.JointFoundations.FND02.Decisions (result)
open Specs.JointFoundations.FND02.LiftMaster
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private AtomicProof.conditionSet AtomicProof.regularity from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private TruthProof.proveGround TruthProof.facts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private Reduction.treeTransfer from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
set_option maxHeartbeats 800000
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {C : Atomic.Codes} {L : Names.Codes}

namespace Transfer
open LiftProof
open private DecisionProof.posF DecisionProof.posReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private SyntaxProof.nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax

/-- Simultaneously interpret the forced theory of a finite list of names.
The list can be reindexed and repeated freely in the premises. -/
def reflectsTheory {n : ℕ} (E : A → A → Prop) (C : Atomic.Codes) (P R p : A)
    (v : Fin n → A) {Y : Type w} [Nonempty Y] (D : Y → Y → Prop) (w : Fin n → Y) :=
  ∀ {m : ℕ} (φ : TupleForm m) (j : Fin m → Fin n),
    forces E C P R Set.univ (v ∘ j) (parse φ) Fin.elim0 p →
    Core.satisfies D φ (w ∘ j)

variable {n m : ℕ} {M : ZFSet.{u}} [Nonempty ↥M]
local notation "BM" => inner Vmem M


theorem countable (sup : SupportedTruth.{u} C L) (localF : LocalFacts.{u} C L)
    (law : laws (M := ZFSet.{u}) Vmem L)
    (tr : Core.transSet Vmem M) (cnt : Countable ↥M)
    (Z : modelsZF BM) (ac : Core.satisfies BM choiceAx default)
    {P R o p : ↥M} (pos : isForcing BM P R o) (hp : BM p P)
    (v : Fin n → ↥M) (nv : ∀ i, isName BM P (v i))
    {d : ℕ} (φ : Tree (Fin m) d) (j : Fin m → Fin n) (a₀ : Fin d → Fin n)
    (step : ∀ (W : ZFSet.{u}) [Nonempty ↥W], modelsZF (inner Vmem W) →
      Core.satisfies (inner Vmem W) choiceAx default → ∀ w,
      reflectsTheory BM C P R p v (inner Vmem W) w →
        ForcingSyntax.truth (inner Vmem W) (w ∘ j) φ (w ∘ a₀)) :
    forces BM C P R Set.univ (v ∘ j) φ (v ∘ a₀) p := by
  obtain ⟨dec,ab,_⟩ := localF M tr Z ac
  have ps := (ExternalGround.groundPoset M tr P R o).mp pos
  have names (i) := (ab.1 P (v i)).mp ((dec.1.1 P (v i)).mpr (nv i))
  obtain ⟨_,_,z,t⟩ := sup (⊥ : TupleForm 0)
  obtain ⟨ex,fc⟩ := t M tr (fun σ hs => Z σ (z hs))
  have lawsM : FormulaTruth.Laws C M := by
    intro I J i hi β k a t b
    have pre := FormulaTruth.preorder tr I J i hi
    obtain ⟨rm,_,re⟩ := AtomicProof.regularity Z pre C (dec.2.1 I J)
    exact forcingLaws BM I J pre C rm re Set.univ a t b
  have atEq : Specs.JointFoundations.FND02.atomicEquivalence C M :=
    TruthProof.proveGround tr fun I J =>
      ⟨dec.2.1 I J,AtomicProof.conditionSet Z _ I J,AtomicProof.conditionSet Z _ I J⟩
  have abs (x : ↥M) := (dec.1.1 P x).symm.trans (ab.1 P x)
  obtain ⟨S,sz,ready⟩ := FormulaTruth.readySupport.{u} C φ
  apply (FormulaTruth.allGenerics tr P R o.val ps _
    (lawsM P R o.val ps (v ∘ j) φ (v ∘ a₀))
    (fun G => ∃ r : ↥M, r.val ∈ G ∧ forces BM C P R Set.univ (v ∘ j) φ (v ∘ a₀) r)
    (fun _ _ => Iff.rfl) p hp).mpr
  intro G gen pg
  obtain ⟨W,ext,_,_,gw,_⟩ := ex _ _ _ G P.property R.property ps gen.1
  let _ : Nonempty ↥W := ⟨⟨G,gw⟩⟩
  obtain ⟨T,tl,pres,_⟩ := extensionTheorem.{u}
  obtain ⟨zw,aw⟩ := (pres M tr Z).2 P R o.val G ps gen W
    (Preservation.changeExt law tl (M := M) (P := P.val) (G := G) ext)
  have values (i) : ∃ x : ↥W, val Vmem L G (v i).val x.val := by
    obtain ⟨x,hx,_⟩ := (law.2.2.2.2.1 G).1 (v i).val
    exact ⟨⟨x,(ext x).mpr ⟨_,(v i).property,names i,hx⟩⟩,hx⟩
  choose w hw using values
  apply (FormulaTruth.truthTree tr lawsM atEq law P R o.val G W ps gen abs ext
    (v ∘ j) (w ∘ j) (fun i => ⟨names _,hw _⟩) φ (ready M tr (fun σ h => Z σ (sz h)))
    (v ∘ a₀) (w ∘ a₀) (fun i => ⟨names _,hw _⟩)).mp
  apply step W zw (aw ac) w
  intro k ψ a h
  obtain ⟨_,_,sub,u⟩ := sup ψ
  have g := (u M tr (fun σ hs => Z σ (sub hs))).2 P R o.val ps (v ∘ a)
    (fun i => names (a i))
  obtain ⟨U,eu,b,hb,real⟩ := (g.2.2.1 G gen).mpr ⟨p,pg,h⟩
  have e : U = W := ZFSet.ext fun x => (eu x).trans (ext x).symm
  subst U
  have e : b = w ∘ a := funext fun i => Subtype.ext
    (((law.2.2.2.2.1 G).1 (v (a i)).val).unique (hb i) (hw (a i)))
  subst b
  exact real

variable {X : Type (u+1)} [Nonempty X] {B : X → X → Prop} {P R o p : X}

theorem poset (sup : SupportedTruth.{u} C L) (localF : LocalFacts.{u} C L)
    (law : laws (M := ZFSet.{u}) Vmem L)
    (wf : WellFounded B) (Z : modelsZF B) (ac : Core.satisfies B choiceAx default)
    (pos : isForcing B P R o) (hp : B p P)
    (v : Fin n → X) (nv : ∀ i, isName B P (v i))
    {d : ℕ} (φ : Tree (Fin m) d) (j : Fin m → Fin n) (a₀ : Fin d → Fin n)
    (step : ∀ (W : ZFSet.{u}) [Nonempty ↥W], modelsZF (inner Vmem W) →
      Core.satisfies (inner Vmem W) choiceAx default → ∀ w,
      reflectsTheory B C P R p v (inner Vmem W) w →
        ForcingSyntax.truth (inner Vmem W) (w ∘ j) φ (w ∘ a₀)) :
    forces B C P R Set.univ (v ∘ j) φ (v ∘ a₀) p := by
  let a : Fin (n+4) → X := Fin.cons P (Fin.cons R (Fin.cons o (Fin.cons p v)))
  let i : Fin n → Fin (n+4) := fun x => x.succ.succ.succ.succ
  have av : a ∘ i = v := by funext x; simp [a,i]
  obtain ⟨M,inst,tr,cnt,zm,am,b,read⟩ := localGround wf Z ac a
  have ps : isForcing (inner Vmem M) (b 0) (b 1) (b 2) :=
    (DecisionProof.posReal (E := inner Vmem M) 0 1 2 b).mp ((read _).mpr ((DecisionProof.posReal (E := B) 0 1 2 a).mpr pos))
  have pb : inner Vmem M (b 3) (b 0) :=
    (memClause (inner Vmem M) b 3 0).mp ((read _).mpr ((memClause B a 3 0).mpr hp))
  have nb (x) : isName (inner Vmem M) (b 0) ((b ∘ i) x) := by
    let _ := interpret (inner Vmem M)
    let _ := interpret B
    apply (SyntaxProof.nameAt 0 (i x) b).mp
    apply (read _).mpr
    apply (SyntaxProof.nameAt 0 (i x) a).mpr
    exact show isName B P ((a ∘ i) x) from av.symm ▸ nv x
  have transfer {k l} (ψ : Tree (Fin k) l) (f : Fin k → Fin n) (g₀ : Fin l → Fin n) :
      forces (inner Vmem M) C (b 0) (b 1) Set.univ ((b ∘ i) ∘ f) ψ ((b ∘ i) ∘ g₀) (b 3) ↔
      forces B C P R Set.univ (v ∘ f) ψ (v ∘ g₀) p := by
    obtain ⟨g,hg⟩ := forcingFormula.{u+1} C ψ (0 : Fin (n+4)) 1 3 ⊤ (i ∘ f) (i ∘ g₀)
    have test {Y : Type (u+1)} [Nonempty Y] (D : Y → Y → Prop) (d : Fin (n+4) → Y) :
        Core.satisfies D g d ↔ forces D C (d 0) (d 1) Set.univ ((d ∘ i) ∘ f)
          ψ ((d ∘ i) ∘ g₀) (d 3) := by
      have e : {x | Core.satisfies D (⊤ : Form (Option (Fin (n+4)))) (fun j => j.elim x d)} =
          Set.univ := by
        let _ := interpret D
        ext
        simp [Core.satisfies]
      have h := hg D d
      rw [e] at h
      exact h
    rw [← av]
    exact (test _ b).symm.trans ((read g).trans (test B a))
  apply (transfer φ j a₀).mp
  apply countable sup localF law tr cnt zm am ps pb (b ∘ i) nb φ j a₀
  intro W _ zw aw w hw
  apply step W zw aw w
  intro k ψ f h
  have e := transfer (parse ψ) f Fin.elim0
  rw [Subsingleton.elim (v ∘ Fin.elim0) (Fin.elim0 : Fin 0 → X),
    Subsingleton.elim ((b ∘ i) ∘ Fin.elim0) (Fin.elim0 : Fin 0 → ↥M)] at e
  exact hw ψ f (e.mpr h)

theorem tree (sup : SupportedTruth.{u} C L) (localF : LocalFacts.{u} C L)
    (law : laws (M := ZFSet.{u}) Vmem L)
    (wf : WellFounded B) (Z : modelsZF B) (ac : Core.satisfies B choiceAx default)
    (res : result B C L) (pre : isPreorder B P R) (top : greatest B P R o) (hp : B p P)
    (v : Fin n → X) (nv : ∀ i, isName B P (v i))
    {d : ℕ} (φ : Tree (Fin m) d) (j : Fin m → Fin n) (a₀ : Fin d → Fin n)
    (step : ∀ (W : ZFSet.{u}) [Nonempty ↥W], modelsZF (inner Vmem W) →
      Core.satisfies (inner Vmem W) choiceAx default → ∀ w,
      reflectsTheory B C P R p v (inner Vmem W) w →
        ForcingSyntax.truth (inner Vmem W) (w ∘ j) φ (w ∘ a₀)) :
    forces B C P R Set.univ (v ∘ j) φ (v ∘ a₀) p := by
  obtain ⟨Q,S,f,pr,one,_⟩ := Reduction.quotientOrder B Z P R o pre top
  obtain ⟨t,ot⟩ := (pr.fn.1.1 o).mp top.1
  obtain ⟨b,pb⟩ := (pr.fn.1.1 p).mp hp
  obtain ⟨c,d,trans⟩ := Reduction.transport.{u+1}
  obtain ⟨maps,inv⟩ := trans B Z P R Q S f pre pr
  choose y hy using fun i => (maps.1.1 (v i)).exists
  have ny (i) := (maps.1.2 _ _ (nv i) (hy i)).1
  have test {k} (ψ : TupleForm k) (a : Fin k → Fin n) :=
    inv C (res.2.1 P R) (res.2.1 Q S) ψ (v ∘ a) (y ∘ a)
      (fun i => ⟨nv _,hy _⟩) p b pb
  apply (Reduction.treeTransfer Z pr maps (res.2.1 P R) (res.2.1 Q S) φ
    (v ∘ j) (y ∘ j) (fun i => ⟨nv _,hy _⟩)
    (v ∘ a₀) (y ∘ a₀) (fun i => ⟨nv _,hy _⟩) p b pb).mpr
  apply poset sup localF law wf Z ac (one t ot) ((pr.onto b).mpr ⟨p,pb⟩) y ny φ j a₀
  intro W _ zw aw w hw
  exact step W zw aw w (fun ψ a h => hw ψ a ((test ψ a).mp h))


theorem preorder (sup : SupportedTruth.{u} C L) (localF : LocalFacts.{u} C L)
    (law : laws (M := ZFSet.{u}) Vmem L)
    (wf : WellFounded B) (Z : modelsZF B) (ac : Core.satisfies B choiceAx default)
    (res : result B C L) (pre : isPreorder B P R) (top : greatest B P R o) (hp : B p P)
    (v : Fin n → X) (nv : ∀ i, isName B P (v i))
    (φ : TupleForm m) (j : Fin m → Fin n)
    (step : ∀ (W : ZFSet.{u}) [Nonempty ↥W], modelsZF (inner Vmem W) →
      Core.satisfies (inner Vmem W) choiceAx default → ∀ w,
      reflectsTheory B C P R p v (inner Vmem W) w →
        Core.satisfies (inner Vmem W) φ (w ∘ j)) :
    forces B C P R Set.univ (v ∘ j) (parse φ) Fin.elim0 p := by
  have h := tree sup localF law wf Z ac res pre top hp v nv (parse φ) j Fin.elim0
  rw [Subsingleton.elim (v ∘ Fin.elim0) (Fin.elim0 : Fin 0 → X)] at h
  apply h
  intro W _ zw aw w hw
  rw [Subsingleton.elim (w ∘ Fin.elim0) (Fin.elim0 : Fin 0 → ↥W)]
  exact (parseCorrect _ _ _ _).mpr (step W zw aw w hw)
end Transfer
open LiftProof

open Codes Codes.Grid

theorem lowerAt {α : Type} (u s l z : α) (v : α → A) :
    Core.satisfies E (lowerMaster u s l z) v ↔
      Core.satisfies E (lowerMaster 0 1 2 3) ![v u,v s,v l,v z] := by
  simp only [lowerMaster,masterF,predenseF,denseOpenF,Core.ball,Core.subset,
    sat_bex,sat_inf,sat_all,sat_imp,sat_eval,memClause,Option.elim]
  rfl

theorem properStep (Z : modelsZF E) (K : SyntaxPrograms.{w}) (u s k l z : A)
    (hp : Core.satisfies E (localProper K.val) ![u,s,k])
    (hl : Core.satisfies E (Specs.JointFoundations.FND02.LiftMaster.assertion K.val) ![l,k])
    (hu : E u l) (hs : E s l) (hz : E z l) (hzu : E z u) :
    Core.satisfies E (lowerMaster 0 1 2 3) ![u,s,l,z] := by
  obtain ⟨H,f,g,lev,fg,gg,el,cnt⟩ := decode Z K l k hl
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E Z
  obtain ⟨D,law,rep,_⟩ := K.property E Z o ho
  have ctx : Truth.Context D K.val := ⟨Z,ho,law,rep⟩
  simp only [localProper,levelTest,elementaryIn,Core.ball,sat_ex,sat_inf,sat_all,sat_imp,
    countIff _ _ Z,graphReal,elemReal ctx,memClause,Option.elim] at hp
  obtain ⟨J,hj,test⟩ := hp
  have lj : Core.satisfies E (hLevel 0 1) ![k,J] := (levelTuple _ _ _).mp hj
  have eq : H = J := extSet Z fun y =>
    (levelMembers _ _ lev y).trans (levelMembers _ _ lj y).symm
  subst J
  have h := test l ⟨⟨⟨cnt,f,fg,g,gg,(elemReal ctx _ _ _ _ _).mp el⟩,hu⟩,hs⟩ z hzu hz
  exact (lowerAt _ _ _ _ _).mp h



section Rename
variable {α β : Type} {n d : ℕ}

/-- Under a new quantifier, keep the previous bound slots and match the new last slots. -/
private def under (f : α ⊕ Fin n → β ⊕ Fin d) : α ⊕ Fin (n+1) → β ⊕ Fin (d+1) :=
  Sum.elim (fun i => Sum.map id Fin.castSucc (f (.inl i)))
    (Fin.lastCases (.inr (Fin.last d)) (fun i => Sum.map id Fin.castSucc (f (.inr i))))

private def renameTree : ∀ {n d}, Tree α n → (α ⊕ Fin n → β ⊕ Fin d) → Tree β d
  | _, _, .bot, _ => .bot
  | _, _, .member i j, f => .member (f i) (f j)
  | _, _, .equal i j, f => .equal (f i) (f j)
  | _, _, .neg t, f => .neg (renameTree t f)
  | _, _, .conj t r, f => .conj (renameTree t f) (renameTree r f)
  | _, _, .ex t, f => .ex (renameTree t (under f))

variable {v : α → A} {w : β → A} {b : Fin n → A} {c : Fin d → A}
omit [Nonempty A] in
private lemma underAgree {f : α ⊕ Fin n → β ⊕ Fin d}
    (h : ∀ i, Sum.elim w c (f i) = Sum.elim v b i) (x : A) :
    ∀ i, Sum.elim w (Fin.snoc c x) (under f i) = Sum.elim v (Fin.snoc b x) i := by
  have old (i : α ⊕ Fin n) :
      Sum.elim w (Fin.snoc c x) (Sum.map id Fin.castSucc (f i)) = Sum.elim v b i := by
    rw [← h i]
    cases f i <;> simp
  rintro (i|i)
  · exact old (.inl i)
  cases i using Fin.lastCases with
  | last => simp [under]
  | cast i => simpa [under] using old (.inr i)

omit [Nonempty A] in
private lemma renameTruth (E : A → A → Prop) (t : Tree α n) (f : α ⊕ Fin n → β ⊕ Fin d)
    (h : ∀ i, Sum.elim w c (f i) = Sum.elim v b i) :
    ForcingSyntax.truth E w (renameTree t f) c ↔ ForcingSyntax.truth E v t b := by
  induction t generalizing d with
  | bot => simp only [renameTree,ForcingSyntax.truth]
  | member | equal => simp only [renameTree,ForcingSyntax.truth,h]
  | neg t ih => simp only [renameTree,ForcingSyntax.truth,ih f h]
  | conj t r ih ir => simp only [renameTree,ForcingSyntax.truth,ih f h,ir f h]
  | ex t ih =>
    rw [renameTree,ForcingSyntax.truth,ForcingSyntax.truth]
    exact exists_congr fun x => ih _ (underAgree h x)

private lemma renameForce (E : A → A → Prop) (C : Atomic.Codes) (P R : A)
    (t : Tree α n) (f : α ⊕ Fin n → β ⊕ Fin d)
    (h : ∀ i, Sum.elim w c (f i) = Sum.elim v b i) :
    forces E C P R Set.univ w (renameTree t f) c = forces E C P R Set.univ v t b := by
  induction t generalizing d with
  | bot => funext p; simp only [renameTree,forces]
  | member | equal => funext p; simp only [renameTree,forces,h]
  | neg t ih => funext p; simp only [renameTree,forces,ih f h]
  | conj t r ih ir => funext p; simp only [renameTree,forces,ih f h,ir f h]
  | ex t ih =>
    funext p
    rw [renameTree,forces,forces]
    have e (x : A) := ih _ (underAgree h x)
    simp only [e]
end Rename

private def masterSlots : Fin 4 ⊕ Fin 0 → Fin 5 ⊕ Fin 1 :=
  Sum.elim ![.inl 0,.inl 1,.inl 2,.inr 0] Fin.elim0

private def edgeSlots : Fin 3 ⊕ Fin 2 → Fin 5 ⊕ Fin 1 :=
  Sum.elim ![.inl 1,.inl 0,.inl 0] ![.inl 3,.inr 0]

omit [Nonempty A] in
private lemma masterAgree (w : Fin 5 → A) (m : A) :
    ∀ i, Sum.elim w (![m] : Fin 1 → A) (masterSlots i) =
      Sum.elim ![w 0,w 1,w 2,m] Fin.elim0 i := by
  rintro (i|i)
  · fin_cases i <;> rfl
  exact Fin.elim0 i

omit [Nonempty A] in
private lemma edgeAgree (w : Fin 5 → A) (m : A) :
    ∀ i, Sum.elim w (![m] : Fin 1 → A) (edgeSlots i) =
      Sum.elim ![w 1,w 0,w 0] ![w 3,m] i := by
  rintro (i|i) <;> fin_cases i <;> rfl

private def body : Tree (Fin 5) 1 :=
  .conj (.member (.inr 0) (.inl 0))
    (.conj (renameTree edge edgeSlots)
      (renameTree (parse (masterF (0 : Fin 4) 1 2 3)) masterSlots))

open private TwoStep.edgeTruth from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep

private lemma masterAt {α : Type} (u s l m : α) (v : α → A) :
    Core.satisfies E (masterF u s l m) v ↔
      Core.satisfies E (masterF 0 1 2 3) ![v u,v s,v l,v m] := by
  simp only [masterF,predenseF,denseOpenF,Core.ball,Core.subset,
    sat_bex,sat_inf,sat_all,sat_imp,sat_eval,memClause,Option.elim]
  rfl

omit [Nonempty A] in
private lemma snocZero (m : A) :
    Fin.snoc (Fin.elim0 : Fin 0 → A) m = ![m] := by
  funext i
  fin_cases i
  rfl

private lemma bodyTruth (w : Fin 5 → A)
    (h : Core.satisfies E (lowerMaster 0 1 2 3) ![w 0,w 1,w 2,w 3]) :
    ForcingSyntax.truth E w (.ex body) Fin.elim0 := by
  rw [lowerMaster,sat_bex] at h
  obtain ⟨m,hm,rest⟩ := h
  rw [sat_inf] at rest
  rw [ForcingSyntax.truth]
  refine ⟨m,?_⟩
  rw [snocZero,body,ForcingSyntax.truth,ForcingSyntax.truth,ForcingSyntax.truth,
    renameTruth E _ _ (edgeAgree w m),renameTruth E _ _ (masterAgree w m),
    TwoStep.edgeTruth,parseCorrect]
  exact ⟨hm,(sat_eval _ _ _ _).mp rest.2,(masterAt _ _ _ _ _).mp rest.1⟩

private lemma bodyForce (w : Fin 5 → A) (P R m v : A)
    (h : forces E C P R Set.univ w body (Fin.snoc Fin.elim0 m) v) :
    Atomic.test E C.member P R m (w 0) v ∧ below E C P R (w 0) (w 1) m (w 3) v ∧
      forces E C P R Set.univ ![w 0,w 1,w 2,m] (parse (masterF 0 1 2 3)) Fin.elim0 v := by
  rw [snocZero,body,forces,forces,forces,
    renameForce E C P R _ _ (edgeAgree w m),renameForce E C P R _ _ (masterAgree w m)] at h
  exact h

/-- Reindex the five parameters once, so properness and elementarity
are interpreted in the same extension at the same level. -/
private lemma inExtension {X : Type (u+1)} [Nonempty X] {B : X → X → Prop}
    {P R b : X} (K : SyntaxPrograms.{u+1}) (u s k l z : X)
    (pr : forces B C P R Set.univ ![u,s,k] (parse (localProper K.val)) Fin.elim0 b)
    (el : forces B C P R Set.univ ![l,k]
      (parse (Specs.JointFoundations.FND02.LiftMaster.assertion K.val)) Fin.elim0 b)
    (hu : Atomic.test B C.member P R u l b) (hs : Atomic.test B C.member P R s l b)
    (hz : Atomic.test B C.member P R z l b) (hzu : Atomic.test B C.member P R z u b)
    {Y : Type (u+1)} [Nonempty Y] {D : Y → Y → Prop} (zw : modelsZF D)
    (w : Fin 5 → Y) (hw : Transfer.reflectsTheory B C P R b ![u,s,l,z,k] D w) :
    ForcingSyntax.truth D w (.ex body) Fin.elim0 := by
  let v : Fin 5 → X := ![u,s,l,z,k]
  have vec {d} (j : Fin d → Fin 5) {a : Fin d → X} (e : v ∘ j = a) (ψ : TupleForm d)
      (h : forces B C P R Set.univ a (parse ψ) Fin.elim0 b) :=
    hw ψ j (show forces B C P R Set.univ (v ∘ j) (parse ψ) Fin.elim0 b by rw [e]; exact h)
  have pw := vec ![0,1,4] (by funext i; fin_cases i <;> rfl) _ pr
  have ew := vec ![2,4] (by funext i; fin_cases i <;> rfl) _ el
  have mw (i j : Fin 5) (h : Atomic.test B C.member P R (v i) (v j) b) :
      D (w i) (w j) :=
    (memClause D (w ∘ (![i,j] : Fin 2 → Fin 5)) 0 1).mp (hw (mem (0 : Fin 2) 1) ![i,j] h)
  rw [show w ∘ (![0,1,4] : Fin 3 → Fin 5) = ![w 0,w 1,w 4] by funext i; fin_cases i <;> rfl] at pw
  rw [show w ∘ (![2,4] : Fin 2 → Fin 5) = ![w 2,w 4] by funext i; fin_cases i <;> rfl] at ew
  exact bodyTruth w (properStep zw K _ _ _ _ _ pw ew
    (mw 0 2 hu) (mw 1 2 hs) (mw 3 2 hz) (mw 3 0 hzu))

theorem extract : Specs.JointFoundations.FND02.ForcedIterandMaster.extract_type.{u} := by
  intro C L X _ B P R o b sup localF law wf Z ac res pre top hb
    K u s k l z nu ns nk nl nz pr el hu hs hz hzu
  let v : Fin 5 → X := ![u,s,l,z,k]
  have nv : ∀ i, isName B P (v i) := by
    intro i
    fin_cases i
    · exact nu
    · exact ns
    · exact nl
    · exact nz
    · exact nk
  have forced : forces B C P R Set.univ v (.ex body) Fin.elim0 b := by
    have h := Transfer.tree sup localF law wf Z ac res pre top hb v nv (.ex body) id Fin.elim0
    rw [Subsingleton.elim (v ∘ Fin.elim0) (Fin.elim0 : Fin 0 → X)] at h
    apply h
    intro W _ zw _ w hw
    rw [Subsingleton.elim (w ∘ Fin.elim0) (Fin.elim0 : Fin 0 → ↥W)]
    exact inExtension K u s k l z pr el hu hs hz hzu zw w hw
  rw [forces] at forced
  obtain ⟨a,ha,ab,m,nm,_,proof⟩ := forced b hb (pre.2.2.1 b hb)
  exact ⟨a,m,ha,ab,nm,bodyForce v P R m a proof⟩

end JointFoundations.FND02.ForcedIterandMaster
