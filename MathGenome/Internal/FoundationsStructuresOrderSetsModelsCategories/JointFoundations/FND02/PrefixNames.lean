import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.PrefixNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.PrefixNames
open Core Core.Inf Truth Specs.JointFoundations.FND02.PrefixNames
open private Truth.tagNe from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary
open private extSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {a o n w m V v C D e r x U : M}

private def Scope (E : M → M → Prop) (r o n x u e : M) :=
  (Sop0 E o x → ∀ s, graphValue E n x s → E s u) ∧
  ∀ y h, graphValue E r y x ∧ graphValue E e y h →
    ∀ z, E z h → E z u ∨ ((Sop7 E o x ∨ Sop8 E o x) ∧ ∃ s, graphValue E n x s ∧ E z s)

private theorem scopeReal {α : Type} (r o n x u e : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (scopeAt r o n x u e) env ↔
    Scope E (env r) (env o) (env n) (env x) (env u) (env e) := by
  let _ := interpret E
  simp only [scopeAt,Scope,Formula.realize_imp,Formula.realize_inf,Formula.realize_sup,
    rop0,rop7,rop8,univClause,existClause,realEval,memReal,Option.elim]

private def DataAt (E : M → M → Prop) (a r v o n e : M) :=
  graphOn E o a ∧ graphOn E n a ∧ graphOn E e a ∧
  ∀ x, E x a → ∃ u, graphValue E e x u ∧ setIncl E u v ∧ Scope E r o n x u e

private theorem extract (k f p t l b : M)
    (h : satisfies E (expression (0 : Fin 12) 1 2 3 4 5 6 7 8 9 10 11)
      ![k,f,p,a,r,t,v,o,l,n,b,e]) : DataAt E a r v o n e := by
  let _ := interpret E
  simp only [Core.satisfies,expression,Formula.realize_inf,Formula.realize_imp,
    Core.subset,Core.ball,univClause,existClause,realEval,realGraph,memReal,scopeReal,
    Option.elim,and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,ho,_,hn,he,_,all⟩ := h
  refine ⟨ho,hn,he,fun x hx => ?_⟩
  obtain ⟨_,u,_,_,hu,sub,sc⟩ := all x hx
  exact ⟨u,hu,sub,sc⟩

private def Rule (E : M → M → Prop) (o w m x s S : M) :=
  (Sop0 E o x → graphValue E w s S) ∧
  ((Sop7 E o x ∨ Sop8 E o x) → Prefix.image E w s S) ∧
  (¬ Sop0 E o x → ¬ (Sop7 E o x ∨ Sop8 E o x) → graphValue E m s S)

private def ruleFormula {α : Type} (o w m x s S : α) : Form α :=
  let block := op7 o x ⊔ op8 o x
  let im := univ ((Core.mem none (some S)).iff
    (Core.bex (some s) (Core.eval (some (some w)) none (some none))))
  (op0 o x).imp (Core.eval w s S) ⊓ block.imp im ⊓
    (op0 o x).not.imp (block.not.imp (Core.eval m s S))

private theorem ruleReal {α : Type} (o w m x s S : α) (env : α → M) :
    @Formula.Realize L M (interpret E) α (ruleFormula o w m x s S) env ↔
    Rule E (env o) (env w) (env m) (env x) (env s) (env S) := by
  let _ := interpret E
  simp only [ruleFormula,Rule,Prefix.image,Core.bex,Formula.realize_iff,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_sup,Formula.realize_not,univClause,existClause,
    rop0,rop7,rop8,realEval,memReal,Option.elim,and_assoc]

private theorem ruleTotal (H : modelsZF E) (ho : graphOn E o a)
    (hw : SisoMap E w v V) (hm : SisoMap E m D C)
    {s : M} (hs : E s D) (hv : Sop0 E o x → E s v) :
    ∃! S, Rule E o w m x s S := by
  by_cases h : Sop0 E o x
  · obtain ⟨S,hS,_⟩ := hw.1.1.2 s (hv h)
    refine ⟨S,⟨fun _ => hS,?_,fun no => (no h).elim⟩,fun T ht => uniq hw.1 (ht.1 h) hS⟩
    rintro (h7|h8)
    · exact (Truth.tagNe H ho (k := 0) (j := 7) (by decide) h h7).elim
    · exact (Truth.tagNe H ho (k := 0) (j := 8) (by decide) h h8).elim
  by_cases q : Sop7 E o x ∨ Sop8 E o x
  · obtain ⟨g,hg,_⟩ := existsRestriction E H w s
    obtain ⟨S,hr,_⟩ := existsRange E H g
    have im : Prefix.image E w s S :=
      fun z => (hr z).trans (exists_congr fun y => restrictedValue H hg y z)
    exact ⟨S,⟨fun z => (h z).elim,fun _ => im,fun _ no => (no q).elim⟩,
      fun T ht => extSet H fun z => (ht.2.1 q z).trans (im z).symm⟩
  obtain ⟨S,hS,_⟩ := hm.1.1.2 s hs
  exact ⟨S,⟨fun z => (h z).elim,fun z => (q z).elim,fun _ _ => hS⟩,
    fun T ht => uniq hm.1 (ht.2.2 h q) hS⟩

private theorem makeGraph (H : modelsZF E) (data : DataAt E a r v o n e)
    (hw : SisoMap E w v V) (hm : SisoMap E m D C)
    (bound : ∀ x s, graphValue E n x s → E s D) :
    ∃ U, graphOn E U a ∧ ∀ x s S, graphValue E n x s → graphValue E U x S →
      Rule E o w m x s S := by
  let lift := fun i : Fin 4 => some (some (some i))
  let φ : Form (Option (Option (Fin 4))) := exist
    (Core.eval (lift 0) (some (some none)) none ⊓
      ruleFormula (lift 1) (lift 2) (lift 3) (some (some none)) none (some none))
  have val (x S) : instanceRel E φ ![n,o,w,m] x S ↔
      ∃ s, graphValue E n x s ∧ Rule E o w m x s S := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,φ,lift,existClause,Formula.realize_inf,
      realEval,ruleReal,Option.elim]
    rfl
  obtain ⟨ho,hn,_,all⟩ := data
  have fn (x) (hx : E x a) : ∃! S, instanceRel E φ ![n,o,w,m] x S := by
    simp only [val]
    obtain ⟨s,hs,_⟩ := hn.1.2 x hx
    obtain ⟨u,_,sub,sc⟩ := all x hx
    obtain ⟨S,hS,un⟩ := ruleTotal H ho hw hm (bound x s hs)
      (x := x) (fun tag => sub s (sc.1 tag s hs))
    refine ⟨S,⟨s,hs,hS⟩,?_⟩
    rintro T ⟨t,ht,hT⟩
    cases uniq hn hs ht
    exact un T hT
  obtain ⟨U,⟨hu,ev⟩,_⟩ := exactGraph E H φ ![n,o,w,m] a fn
  refine ⟨U,hu,?_⟩
  intro x s S hs hS
  obtain ⟨t,ht,rule⟩ := (val x S).mp ((ev x S).mp hS).2
  cases uniq hn hs ht
  exact rule

omit [Nonempty M] in
private theorem imageSub {s S : M} (hw : SisoMap E w v V)
    (im : Prefix.image E w s S) : setIncl E S V := by
  intro z hz
  obtain ⟨y,_,hy⟩ := (im z).mp hz
  exact hw.into hy

private theorem construct (H : modelsZF E) (data : DataAt E a r v o n e)
    (hw : SisoMap E w v V) (hm : SisoMap E m D C)
    (bound : ∀ x s, graphValue E n x s → E s D) :
    ∃ U, labels E a o n w m V C U := by
  obtain ⟨U,hu,rule⟩ := makeGraph H data hw hm bound
  obtain ⟨ho,hn,_⟩ := data
  let _ := interpret E
  simp only [labels,Core.satisfies,rop0,rop7,rop8,rop1,rop2,rvarMatch,rblockMatch]
  refine ⟨U,hu,?_,?_⟩
  · intro x S hS
    obtain ⟨s,hs,_⟩ := hn.1.2 x (dom hu hS)
    have h := rule x s S hs hS
    by_cases z : Sop0 E o x
    · exact .inl (hw.into (h.1 z))
    by_cases b : Sop7 E o x ∨ Sop8 E o x
    · exact .inr (.inl (imageSub hw (h.2.1 b)))
    exact .inr (.inr (hm.into (h.2.2 z b)))
  intro x hx
  obtain ⟨s,hs,_⟩ := hn.1.2 x hx
  obtain ⟨S,hS,_⟩ := hu.1.2 x hx
  have h := rule x s S hs hS
  refine ⟨fun tag => ⟨s,S,hs,hS,h.1 tag⟩,?_,?_⟩
  · intro tag
    have im := h.2.1 tag
    refine ⟨⟨s,S,hs,hS,?_⟩,fun T hT => imageSub hw ((rule x s T hs hT).2.1 tag)⟩
    intro y Y hy
    constructor
    · exact fun ys => (im Y).mpr ⟨y,ys,hy⟩
    · intro ys
      obtain ⟨z,hz,hzy⟩ := (im Y).mp ys
      exact hw.left hzy hy ▸ hz
  · intro tag y Y hy hY
    apply (rule x y Y hy hY).2.2
    · intro z
      rcases tag with t|t
      · exact Truth.tagNe H ho (k := 0) (j := 1) (by decide) z t
      · exact Truth.tagNe H ho (k := 0) (j := 2) (by decide) z t
    · rintro b
      rcases tag with t|t <;> rcases b with q|q
      · exact Truth.tagNe H ho (k := 1) (j := 7) (by decide) t q
      · exact Truth.tagNe H ho (k := 1) (j := 8) (by decide) t q
      · exact Truth.tagNe H ho (k := 2) (j := 7) (by decide) t q
      · exact Truth.tagNe H ho (k := 2) (j := 8) (by decide) t q

omit [Nonempty M] in
private theorem moveTag {d X O : M} (so : same E d o O) (dx : graphValue E d x X) (i : ℕ) :
    (∃ z, Num E i z ∧ Stag E o x z) ↔ (∃ z, Num E i z ∧ Stag E O X z) :=
  exists_congr fun z => and_congr_right' (so x X dx z)

theorem recode : Specs.JointFoundations.FND02.PrefixNames.recode_type.{w} := by
  intro M inst E H _ k f p a r t v o l n b e d A w V m D C expr hd hw hm bound
  let _ := interpret E
  simp only [Core.satisfies,risoMap] at hd hw hm
  change SisoMap E d a A at hd
  change SisoMap E w v V at hw
  change SisoMap E m D C at hm
  have data := extract k f p t l b expr
  refine ⟨construct H data hw hm bound,?_⟩
  intro U lab R O N Yctx _ edges _ _ hyctx so sn ctx
  simp only [labels,Core.satisfies,rop0,rop7,rop8,rop1,rop2,rvarMatch,rblockMatch] at lab
  obtain ⟨hu,_,matchAt⟩ := lab
  obtain ⟨_,hn,he,all⟩ := data
  constructor
  · intro X W hX ew
    obtain ⟨x,dx⟩ := (hd.2.1 X).mp hX
    have hx := dom hd.1 dx
    obtain ⟨u,eu,_,sc⟩ := all x hx
    have im := ctx x X u W dx eu ew
    refine ⟨imageSub hw im,?_⟩
    simp only [Core.satisfies,scopeReal]
    change Scope E R O N X W Yctx
    constructor
    · intro tag S hS
      have old := (moveTag so dx 0).mpr tag
      obtain ⟨s,T,hs,ht,ws⟩ := (matchAt x hx).1 old
      have eq : T = S := uniq hu ht ((sn x X dx S).mpr hS)
      cases eq
      exact (im S).mpr ⟨s,sc.1 old s hs,ws⟩
    · rintro Y B ⟨edge,eb⟩ Z hz
      obtain ⟨y,dy⟩ := (hd.2.1 Y).mp (dom hyctx eb)
      obtain ⟨h,eh,_⟩ := he.1.2 y (dom hd.1 dy)
      obtain ⟨z,zh,wz⟩ := (ctx y Y h B dy eh eb Z).mp hz
      rcases sc.2 y h ⟨(edges y Y x X dy dx).mpr edge,eh⟩ z zh with zu|⟨tag,s,hs,zs⟩
      · exact .inl ((im Z).mpr ⟨z,zu,wz⟩)
      obtain ⟨q,Q,hq,hQ,mem⟩ := ((matchAt x hx).2.1 tag).1
      have eq : s = q := uniq hn hs hq
      cases eq
      exact .inr ⟨tag.elim (fun h => Or.inl ((moveTag so dx 7).mp h)) (fun h => Or.inr ((moveTag so dx 8).mp h)),
        Q,(sn x X dx Q).mp hQ,(mem z Z wz).mp zs⟩
  · intro T u W dt eu empty ew z hz
    obtain ⟨y,hy,_⟩ := (ctx t T u W dt eu ew z).mp hz
    exact empty y hy

end JointFoundations.FND02.PrefixNames
