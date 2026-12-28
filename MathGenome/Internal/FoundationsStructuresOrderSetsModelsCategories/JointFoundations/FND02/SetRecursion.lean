import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SetRecursion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Recursion
open private extSet unionSet two memReal eqReal graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut restrOn restrOfSub valSub realEval realGraph realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {A R d e f g x b : M}
variable {k : ℕ} {p : Rule k} {v : Fin k → M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

theorem noCycles : Specs.JointFoundations.FND02.noCycles_type.{w} := by
  intro M _ E A R wf b sub h x hx
  obtain ⟨i,hi,m⟩ := wf b sub ⟨x,hx⟩
  obtain ⟨j,hj,r⟩ := h i hi
  exact m j hj r

omit [Nonempty M] in
private theorem predSub (hd : closedDomain E A R d) (hx : E x d)
    (hb : predecessors E A R x b) : incl E b d := by
  intro y hy
  obtain ⟨a,r⟩ := (hb y).mp hy
  exact hd.2 x hx y a r

theorem solutionAgreement : Specs.JointFoundations.FND02.solutionAgreement_type.{w} := by
  intro M _ E H k p v A R wf step d f e g hf hg
  let bad := fun x => E x e ∧ ∃ y, graphValue E f x y ∧ ¬ graphValue E g x y
  obtain ⟨B,hB⟩ := cut H d bad (k := 3)
    (mem v0 (some 0) ⊓ exist (eval (↑₂ 1) v1 v0 ⊓ (eval (↑₂ 2) v1 v0).not))
    (fun j => if j = 0 then e else if j = 1 then f else g) (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies, existClause, Formula.realize_inf, realEval, memReal, Formula.realize_not]
      exact Iff.rfl)
  intro x hx he y hy
  by_contra hn
  obtain ⟨i,hi,m⟩ := wf B (fun t h => hf.1.1 t ((hB t).mp h).1)
    ⟨x,(hB x).mpr ⟨hx,he,y,hy,hn⟩⟩
  obtain ⟨hd,hj,u,hu,nu⟩ := (hB i).mp hi
  obtain ⟨b,hb,r,hr,z,hz,kz⟩ := hf.2.2 i hd
  obtain ⟨c,hc,s,hs,t,ht,kt⟩ := hg.2.2 i hj
  have bc : b = c := extSet H fun a => (hb a).trans (hc a).symm
  subst c
  have l := predSub hf.1 hd hb
  have gr := restrOn H hf.2.1 l hr
  have sub : incl E r g := by
    intro w hw
    obtain ⟨h,j,hj',a,q⟩ := (hr w).mp hw
    have ga : graphValue E g j a := by
      by_contra n
      exact m j ((hB j).mpr ⟨l j hj',predSub hg.1 hj hb j hj',a,⟨w,h,q⟩,n⟩) ((hb j).mp hj').2
    obtain ⟨w',h',q'⟩ := ga
    rwa [(pairExists E H j a).unique q q']
  have rs := (existsRestriction E H g b).unique (restrOfSub H hg.2.1 gr sub) hs
  subst s
  rw [(hf.2.1.1.2 i hd).unique hu hz,(step i (hf.1.1 i hd) b hb r gr).unique kz kt] at nu
  exact nu ht

private theorem solUnique (H : modelsZF E) (wf : minimalProperty E A R)
    (step : totalRule E p v A R) (hf : solution E p v A R d f)
    (hg : solution E p v A R d g) : f = g := by
  apply graphExt H hf.2.1 hg.2.1
  intro i y
  have h (hi : E i d) := solutionAgreement E H p v A R wf step d f d g hf hg i hi hi y
  have l (hi : E i d) := solutionAgreement E H p v A R wf step d g d f hg hf i hi hi y
  exact ⟨fun a => h ((hf.2.1.1.1 i).mpr ⟨y,a⟩) a,fun a => l ((hg.2.1.1.1 i).mpr ⟨y,a⟩) a⟩

private theorem coneUnique (H : modelsZF E) (wf : minimalProperty E A R)
    (step : totalRule E p v A R) (hf : coneSolution E p v A R x f)
    (hg : coneSolution E p v A R x g) : f = g := by
  obtain ⟨d,a,h⟩ := hf
  obtain ⟨e,b,l⟩ := hg
  have de : d = e := extSet H fun i => ⟨a.2.2 e b.1 b.2.1 i,b.2.2 d a.1 a.2.1 i⟩
  subst e
  exact solUnique H wf step h l

variable {α : Type}
private def closedF (a r d : α) : Form α :=
  subset d a ⊓ ball d (ball (↑₁ a) ((eval (↑₂ r) v0 v1).imp (mem v0 (↑₂ d))))

private theorem closedReal (a r d : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (closedF a r d) s ↔
    closedDomain E (s a) (s r) (s d) := by
  let _ := interpret E
  simp only [closedF, Core.subset, Core.ball, univClause, Formula.realize_inf,
    Formula.realize_imp, memReal, realEval, Option.elim, closedDomain, incl]

private def coneF (a r x d : α) : Form α :=
  closedF a r d ⊓ (mem x d ⊓ univ ((closedF (↑₁ a) (↑₁ r) v0).imp
    ((mem (↑₁ x) v0).imp (subset (↑₁ d) v0))))

private theorem coneReal (a r x d : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (coneF a r x d) s ↔
    cone E (s a) (s r) (s x) (s d) := by
  let _ := interpret E
  simp only [coneF, Core.subset, Core.ball, univClause, Formula.realize_inf,
    Formula.realize_imp, memReal, closedReal, Option.elim, cone, incl]

private def predF (a r x b : α) : Form α :=
  exactSet (mem v0 (↑₁ a) ⊓ eval (↑₁ r) v0 (↑₁ x)) b

private theorem predReal (a r x b : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (predF a r x b) s ↔
    predecessors E (s a) (s r) (s x) (s b) := by
  let _ := interpret E
  simp only [predF, exactSet, univClause, Formula.realize_inf,
    Formula.realize_iff, memReal, realEval, Option.elim, predecessors]

private def ruleF (p : Rule k) (u : Fin k → α) (x g y : α) : Form α :=
  Formula.relabel (fun i => i.elim y (fun j => j.elim g (fun l => l.elim x u))) p

private theorem ruleReal (p : Rule k) (u : Fin k → α) (x g y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (ruleF p u x g y) s ↔
    ruleValue E p (s ∘ u) (s x) (s g) (s y) := by
  let _ := interpret E
  unfold ruleF ruleValue Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  rcases j with (_ | _ | _ | i) <;> rfl

private def solF (p : Rule k) (u : Fin k → α) (a r d f : α) : Form α :=
  closedF a r d ⊓ (functionGraph f d ⊓ ball d (exist
    (predF (↑₂ a) (↑₂ r) v1 v0 ⊓ exist (restriction (↑₃ f) v1 v0 ⊓
      exist (eval (↑₄ f) v3 v0 ⊓ ruleF p (fun i => ↑₄ (u i)) v3 v1 v0)))))

private theorem solReal (p : Rule k) (u : Fin k → α) (a r d f : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (solF p u a r d f) s ↔
    solution E p (s ∘ u) (s a) (s r) (s d) (s f) := by
  let _ := interpret E
  simp only [solF, Core.ball, univClause, existClause, Formula.realize_inf,
    Formula.realize_imp, memReal, closedReal, realGraph, predReal, realRestr,
    realEval, ruleReal, Option.elim, solution]
  exact Iff.rfl

private def coneRel (p : Rule k) : Form (Option (Option (Fin (k+2)))) :=
  exist (coneF (↑₃ 0) (↑₃ (Fin.succ 0)) v2 v0 ⊓
    solF p (fun i => ↑₃ i.succ.succ) (↑₃ 0) (↑₃ (Fin.succ 0)) v0 v1)

private theorem coneRelSpec (p : Rule k) (v : Fin k → M) (A R x f : M) :
    instanceRel E (coneRel p) (Fin.cons A (Fin.cons R v)) x f ↔
    coneSolution E p v A R x f := by
  let _ := interpret E
  simp only [instanceRel, Core.satisfies, coneRel, existClause, Formula.realize_inf,
    coneReal, solReal, Option.elim, Fin.cons_zero, Fin.cons_succ, coneSolution, Function.comp_def]

private theorem transfer (H : modelsZF E) (hf : solution E p v A R d f)
    (hg : graphOn E g e) (sub : incl E f g) (hx : E x d) :
    ∃ b, predecessors E A R x b ∧ ∃ r, isRestriction E g b r ∧
      ∃ y, graphValue E g x y ∧ ruleValue E p v x r y := by
  obtain ⟨b,hb,r,hr,y,hy,k⟩ := hf.2.2 x hx
  exact ⟨b,hb,r,restrOfSub H hg (restrOn H hf.2.1 (predSub hf.1 hx hb) hr)
    (fun z hz => sub z ((hr z).mp hz).1),y,valSub sub hy,k⟩

theorem glueCones : Specs.JointFoundations.FND02.glueCones_type.{w} := by
  intro M _ E H k p v A R wf step b _ localSol
  have h (x : M) (hx : E x b) :
      ∃! f, instanceRel E (coneRel p) (Fin.cons A (Fin.cons R v)) x f := by
    obtain ⟨f,hf⟩ := localSol x hx
    exact ⟨f,(coneRelSpec p v A R x f).mpr hf,fun g hg =>
      coneUnique H wf step ((coneRelSpec p v A R x g).mp hg) hf⟩
  obtain ⟨S,hS,_⟩ := exactImage E H _ _ b h
  have Sspec (f : M) : E f S ↔ ∃ x, E x b ∧ coneSolution E p v A R x f := by
    simp only [hS,coneRelSpec]
  obtain ⟨F,hF⟩ := unionSet H S
  obtain ⟨d,hd,_⟩ := existsDomain E H F
  have part (f : M) (hf : E f S) : ∃ e, solution E p v A R e f := by
    obtain ⟨_,_,e,_,l⟩ := (Sspec f).mp hf
    exact ⟨e,l⟩
  have sub (f : M) (hf : E f S) : incl E f F :=
    fun z hz => (hF z).mpr ⟨f,hf,hz⟩
  have dom (f e : M) (hf : E f S) (l : graphOn E f e) : incl E e d := by
    intro x hx
    obtain ⟨y,hy⟩ := (l.1.1 x).mp hx
    exact (hd x).mpr ⟨y,valSub (sub f hf) hy⟩
  have cover (x : M) (hx : E x d) :
      ∃ f e, E f S ∧ solution E p v A R e f ∧ E x e := by
    obtain ⟨y,z,hz,q⟩ := (hd x).mp hx
    obtain ⟨f,hf,l⟩ := (hF z).mp hz
    obtain ⟨e,m⟩ := part f hf
    exact ⟨f,e,hf,m,(m.2.1.1.1 x).mpr ⟨y,z,l,q⟩⟩
  have graph : graphOn E F d := by
    refine ⟨⟨hd,?_⟩,?_⟩
    · intro x hx
      obtain ⟨f,e,hf,l,he⟩ := cover x hx
      obtain ⟨y,hy,u⟩ := l.2.1.1.2 x he
      refine ⟨y,valSub (sub f hf) hy,?_⟩
      rintro t ⟨z,hz,q⟩
      obtain ⟨g,hg,w⟩ := (hF z).mp hz
      obtain ⟨a,m⟩ := part g hg
      have hgt : graphValue E g x t := ⟨z,w,q⟩
      exact u t (solutionAgreement E H p v A R wf step a g e f m l x
        ((m.2.1.1.1 x).mpr ⟨t,hgt⟩) he t hgt)
    · intro z hz
      obtain ⟨f,hf,w⟩ := (hF z).mp hz
      obtain ⟨e,l⟩ := part f hf
      obtain ⟨x,hx,q⟩ := l.2.1.2 z w
      exact ⟨x,dom f e hf l.2.1 x hx,q⟩
  refine ⟨S,F,d,Sspec,hF,⟨?_,?_⟩,graph,?_⟩
  · intro x hx
    obtain ⟨_,_,_,l,i⟩ := cover x hx
    exact l.1.1 x i
  · intro x hx y hy r
    obtain ⟨f,e,hf,l,i⟩ := cover x hx
    exact dom f e hf l.2.1 y (l.1.2 x i y hy r)
  · intro x hx
    obtain ⟨f,e,hf,l,i⟩ := cover x hx
    exact transfer H l graph (sub f hf) i

private theorem insertGraph (H : modelsZF E) (hf : graphOn E f d)
    (hx : ¬ E x d) (he : ∀ i, E i e ↔ E i d ∨ i = x) (y : M) :
    ∃ g, graphOn E g e ∧ incl E f g ∧ graphValue E g x y := by
  let q : Form (Option (Option (Fin 3))) :=
    eval (↑₂ 0) v1 v0 ⊔ (Core.eq v1 (↑₂ 1) ⊓ Core.eq v0 (↑₂ 2))
  let u : Fin 3 → M := fun j => if j = 0 then f else if j = 1 then x else y
  have spec (i t : M) : instanceRel E q u i t ↔ graphValue E f i t ∨ (i = x ∧ t = y) := by
    let _ := interpret E
    simp only [instanceRel, Core.satisfies, q, Formula.realize_sup, Formula.realize_inf,
      realEval, eqReal]
    exact Iff.rfl
  have total (i : M) (hi : E i e) : ∃! t, instanceRel E q u i t := by
    rcases (he i).mp hi with h | rfl
    · obtain ⟨t,ht,l⟩ := hf.1.2 i h
      refine ⟨t,(spec i t).mpr (.inl ht),?_⟩
      intro z hz
      rcases (spec i z).mp hz with k | ⟨rfl,_⟩
      · exact l z k
      · exact (hx h).elim
    · refine ⟨y,(spec i y).mpr (.inr ⟨rfl,rfl⟩),?_⟩
      intro z hz
      rcases (spec i z).mp hz with k | k
      · exact (hx ((hf.1.1 i).mpr ⟨z,k⟩)).elim
      · exact k.2
  obtain ⟨g,⟨hg,h⟩,_⟩ := exactGraph E H q u e total
  refine ⟨g,hg,?_,(h x y).mpr ⟨(he x).mpr (.inr rfl),(spec x y).mpr (.inr ⟨rfl,rfl⟩)⟩⟩
  intro z hz
  obtain ⟨i,hi,t,k⟩ := hf.2 z hz
  obtain ⟨w,hw,l⟩ := (h i t).mpr
    ⟨(he i).mpr (.inl hi),(spec i t).mpr (.inl ⟨z,hz,k⟩)⟩
  rwa [(pairExists E H i t).unique k l]

private theorem extendSolution (H : modelsZF E) (step : totalRule E p v A R)
    (hf : solution E p v A R d f) (hx : E x A) (hb : predecessors E A R x b)
    (l : incl E b d) :
    ∃ e g, (∀ i, E i e ↔ E i d ∨ i = x) ∧ solution E p v A R e g := by
  by_cases h : E x d
  · exact ⟨d,f,fun i => ⟨Or.inl,fun t => t.elim id (fun eq => eq.symm ▸ h)⟩,hf⟩
  obtain ⟨e,he⟩ := cut H A (fun i => E i d ∨ i = x) (k := 2)
    (mem v0 (some 0) ⊔ Core.eq v0 (some 1)) (fun j => if j = 0 then d else x)
    (by
      intro i
      let _ := interpret E
      simp only [Core.satisfies, Formula.realize_sup, memReal, eqReal]
      exact Iff.rfl)
  have ins (i : M) : E i e ↔ E i d ∨ i = x :=
    (he i).trans ⟨And.right,fun k => ⟨k.elim (hf.1.1 i) (fun eq => eq.symm ▸ hx),k⟩⟩
  obtain ⟨r,hr,_⟩ := existsRestriction E H f b
  have gr := restrOn H hf.2.1 l hr
  obtain ⟨y,hy,_⟩ := step x hx b hb r gr
  obtain ⟨g,hg,sub,val⟩ := insertGraph H hf.2.1 h ins y
  refine ⟨e,g,ins,⟨fun i hi => ((he i).mp hi).1,?_⟩,hg,?_⟩
  · intro i hi j hj rji
    apply (ins j).mpr
    left
    rcases (ins i).mp hi with k | eq
    · exact hf.1.2 i k j hj rji
    · subst i
      exact l j ((hb j).mpr ⟨hj,rji⟩)
  · intro i hi
    rcases (ins i).mp hi with k | eq
    · exact transfer H hf hg sub k
    · subst i
      exact ⟨b,hb,r,restrOfSub H hg gr (fun z hz => sub z ((hr z).mp hz).1),y,val,hy⟩

private theorem solveCone (H : modelsZF E) (wf : minimalProperty E A R)
    (step : totalRule E p v A R) (hx : E x A)
    (ih : ∀ y, E y A → graphValue E R y x → ∃ g, coneSolution E p v A R y g) :
    ∃ g, coneSolution E p v A R x g := by
  obtain ⟨b,hb⟩ := cut H A (fun y => graphValue E R y x) (k := 2)
    (eval (some 0) v0 (some 1)) (fun j => if j = 0 then R else x)
    (fun _ => (graphFormulas E _ _ _ _).2.1)
  have sub : incl E b A := fun y h => ((hb y).mp h).1
  obtain ⟨S,F,d,hS,hF,h⟩ := glueCones E H p v A R wf step b sub
    (fun y hy => ih y (sub y hy) ((hb y).mp hy).2)
  have l : incl E b d := by
    intro y hy
    obtain ⟨f,hf⟩ := ih y (sub y hy) ((hb y).mp hy).2
    have memS := (hS f).mpr ⟨y,hy,hf⟩
    obtain ⟨c,hc,m⟩ := hf
    obtain ⟨t,z,hz,q⟩ := (m.2.1.1.1 y).mp hc.2.1
    exact (h.2.1.1.1 y).mpr ⟨t,z,(hF z).mpr ⟨f,memS,hz⟩,q⟩
  obtain ⟨e,g,he,hg⟩ := extendSolution H step h hx hb l
  refine ⟨g,e,⟨hg.1,(he x).mpr (.inr rfl),?_⟩,hg⟩
  intro a ha xa i hi
  rcases (he i).mp hi with k | eq
  · obtain ⟨t,z,hz,q⟩ := (h.2.1.1.1 i).mp k
    obtain ⟨f,hf,w⟩ := (hF z).mp hz
    obtain ⟨y,hy,c,hc,m⟩ := (hS f).mp hf
    exact hc.2.2 a ha (ha.2 x xa y (sub y hy) ((hb y).mp hy).2) i
      ((m.2.1.1.1 i).mpr ⟨t,z,w,q⟩)
  · exact eq.symm ▸ xa

theorem setRecursion : Specs.JointFoundations.FND02.setRecursion_type.{w} := by
  intro M _ E H k p v A R wf step
  let bad := fun x => ¬ ∃ f, coneSolution E p v A R x f
  obtain ⟨B,hB⟩ := cut H A bad (exist (coneRel p)).not (Fin.cons A (Fin.cons R v))
    (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies, Formula.realize_not, existClause]
      exact not_congr (exists_congr fun f => coneRelSpec p v A R x f))
  have allSol (x : M) (hx : E x A) : ∃ f, coneSolution E p v A R x f := by
    by_contra n
    obtain ⟨i,hi,m⟩ := wf B (fun t h => ((hB t).mp h).1) ⟨x,(hB x).mpr ⟨hx,n⟩⟩
    obtain ⟨a,l⟩ := (hB i).mp hi
    apply l
    apply solveCone H wf step a
    intro y hy r
    by_contra h
    exact m y ((hB y).mpr ⟨hy,h⟩) r
  constructor
  · intro x hx
    obtain ⟨f,hf⟩ := allSol x hx
    exact ⟨f,hf,fun _ hg => coneUnique H wf step hg hf⟩
  obtain ⟨S,F,d,hS,hF,h⟩ := glueCones E H p v A R wf step A (fun _ => id) allSol
  have eq : d = A := by
    apply extSet H
    intro x
    refine ⟨h.1.1 x,?_⟩
    intro hx
    obtain ⟨f,hf⟩ := allSol x hx
    have memS := (hS f).mpr ⟨x,hx,hf⟩
    obtain ⟨c,hc,m⟩ := hf
    obtain ⟨t,z,hz,q⟩ := (m.2.1.1.1 x).mp hc.2.1
    exact (h.2.1.1.1 x).mpr ⟨t,z,(hF z).mpr ⟨f,memS,hz⟩,q⟩
  subst d
  exact ⟨F,h,fun _ hg => solUnique H wf step hg h⟩

end JointFoundations.FND02
