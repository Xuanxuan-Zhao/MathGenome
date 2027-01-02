import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentUltrapower
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ChangeBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SeedOrdinal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ExtenderTruth

open JointFoundations.FND02
namespace PC2D1.FND06.DescentUltrapower
open DescentDiagram Iteration PreExtender ExtenderTruth ChangeBase FiniteClosure
universe u
noncomputable section

variable {S P T X Y Z : Model.{u}}

private theorem retained {h : Hull.{u}} (ht : h.Lifts Z.set T.set)
    {τ : Z.S.X → T.S.X} (lt : ∀ z, h.Lifts (Z.val z) (T.val (τ z)))
    {x} {y : T.S.X} (l : h.Lifts x (T.val y)) : y ∈ Set.range τ := by
  obtain ⟨i,hi,ei⟩ := l
  obtain ⟨k,hk,ek⟩ := ht
  have m : h.V.val (h.j i) ∈ h.V.val (h.j k) := by
    rw [ei,ek]
    exact ZFSet.mem_range.mpr ⟨y,rfl⟩
  have r : h.H.S.r i k ↔ h.V.S.r (h.j i) (h.j k) :=
    h.elem (Core.mem (0 : Fin 2) 1) ![i,k]
  have n := (memCollapse h.H.images h.H.inj).mpr
    (r.mpr ((memCollapse h.V.images h.V.inj).mp m))
  rw [hk] at n
  obtain ⟨z,hz⟩ := ZFSet.mem_range.mp n
  obtain ⟨b,hb,eb⟩ := lt z
  exact ⟨z,T.inj (eb.symm.trans ((congrArg (h.V.val ∘ h.j) (h.H.inj (hb.trans hz))).trans ei))⟩

private theorem evalRange {τ : Z.S.X → T.S.X} (el : SetTheory.elementary Z.S.r T.S.r τ)
    (f b : Z.S.X) {y : T.S.X}
    (ev : ∀ t, Core.graphValue T.S.r (τ f) (τ b) t ↔ t = y) : y ∈ Set.range τ := by
  have q := el (Core.exist (Core.eval (some (0 : Fin 2)) (some 1) none)) ![f,b]
  simp only [Core.satisfies,existClause,evalReal,Option.elim] at q
  obtain ⟨z,hz⟩ := q.mpr ⟨y,(ev y).mpr rfl⟩
  have v := el (Core.eval (0 : Fin 3) 1 2) ![f,b,z]
  simp only [Core.satisfies,evalReal] at v
  exact ⟨z,(ev _).mp (v.mp hz)⟩

private theorem generators (a : Active S.S P.S T.S) :
    ∃ seed : a.B.Lg → T.S.X, (∀ b, T.val (seed b) = S.val b.val) ∧
    ∀ (f : Fn a.B) b t, Core.graphValue T.S.r (a.map f.val) (seed b) t ↔
      t = a.repr (name a.F a.rank (f,b)) := by
  let j := fun x => name a.F a.rank (a.const x,⟨a.B.κ,a.B.lt⟩)
  have cj (x b) : j x = name a.F a.rank (a.const x,b) := by
    apply (same a.fragment a.F a.rank _ _).mpr
    apply (eqIff a.fragment a.F _ _).mpr
    exact (bigTrue a.F).mono fun w _ => (a.constant x _).trans (a.constant x _).symm
  obtain ⟨I,H⟩ := SeedOrdinal.seeds a.fragment a.F a.rank a.const j a.constant cj
  let s := fun b => name a.F a.rank (I,b)
  have wf : WellFounded S.S.r :=
    Subrelation.wf (r := InvImage (· < ·) (fun x => (S.val x).rank))
      (fun h => ZFSet.rank_lt_of_mem ((memCollapse S.images S.inj).mpr h))
      (InvImage.wf _ wellFounded_lt)
  refine ⟨a.repr ∘ s,seedCollapse a _ ?_ wf S.images T.images,?_⟩
  · intro b t
    obtain ⟨x,rfl⟩ := a.repr.surjective t
    have m : edge a.F a.rank x (s b) ↔ T.S.r (a.repr x) (a.repr (s b)) :=
      a.iso (Core.mem (0 : Fin 2) 1) ![x,s b]
    simp only [Function.comp_apply,← m,a.repr.injective.eq_iff]
    exact H.initial b x
  · intro f b t
    obtain ⟨x,rfl⟩ := a.repr.surjective t
    let _ : Nonempty (Ult a.F a.rank) := ⟨x⟩
    have q := a.iso (Core.eval (0 : Fin 3) 1 2) ![j f.val,s b,x]
    simp only [Core.truth,evalReal] at q
    rw [a.repr.injective.eq_iff]
    exact q.symm.trans (H.evaluation f b x)

private theorem factor {R U W V : Type u} (n : R → U) (v : R → V) (τ : W → V)
    (onto : Function.Surjective n) (inj : Function.Injective τ)
    (ker : ∀ x y, n x = n y ↔ v x = v y)
    (forward : ∀ x, v x ∈ Set.range τ) (back : ∀ z, τ z ∈ Set.range v) :
    ∃ d : U ≃ W, ∀ x, τ (d (n x)) = v x := by
  choose r hr using onto
  have lift (u) : ∃ z, τ z = v (r u) := forward _
  choose k hk using lift
  have eq (x) : τ (k (n x)) = v x := (hk _).trans ((ker _ _).mp (hr _))
  have one : Function.Injective k := by
    intro x y h
    have e := (ker (r x) (r y)).mpr ((hk _).symm.trans ((congrArg τ h).trans (hk _)))
    rwa [hr,hr] at e
  have all : Function.Surjective k := by
    intro z
    obtain ⟨x,hx⟩ := back z
    exact ⟨n x,inj ((eq x).trans hx)⟩
  exact ⟨Equiv.ofBijective k ⟨one,all⟩,eq⟩

theorem identify : expected.{u} := by
  intro S P T X Y Z a h _ _ ht σ π τ _ _ el ls _ lt B br bs sq H e ge j _ comm reps
  obtain ⟨F,useF,code⟩ := transfer sq.source e.toShort
  have U := code _ e.codes
  have V : Graph a.F (σ e.graph) := by
    rw [ge]
    constructor
    · intro A
      let D : (supplier a.B).Input := ⟨_,(a.agree _).mp A.property⟩
      rw [a.uses A D rfl]
      exact a.E.codes.1 D
    · intro z hz
      obtain ⟨D,x,y,hx,hy,p⟩ := a.E.codes.2 z hz
      let A : a.B.Input := ⟨_,(a.agree _).mpr D.property⟩
      exact ⟨A,x,y,hx,by rw [a.uses A D rfl]; exact hy,p⟩
  let f : Fn B → Fn a.B := fun x => ⟨π x.val,moveFn sq x⟩
  let b : B.Lg → a.B.Lg := fun i => ⟨σ i.val,moveSeed sq i⟩
  let ρ : Rep B → Ordinal.{u} := a.rank ∘ moved f b
  let v := a.repr ∘ name a.F a.rank ∘ moved f b
  have inj : Function.Injective τ := by
    intro x y q
    have t : x = y ↔ τ x = τ y := el (Core.eq (0 : Fin 2) 1) ![x,y]
    exact t.mpr q
  have onto : Function.Surjective (name F ρ) := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have ker (x y) : name F ρ x = name F ρ y ↔ v x = v y :=
    (moveEqual sq H a.fragment U V f b (fun _ => rfl) (fun _ => rfl) ρ a.rank x y).trans
      a.repr.injective.eq_iff.symm
  have forward (x : Rep B) : v x ∈ Set.range τ := by
    obtain ⟨seed,hs,ev⟩ := generators (S := S) (P := P) (T := T) a
    have l : h.Lifts (X.val x.2.val) (T.val (seed (b x.2))) := by
      rw [hs]
      exact ls _
    obtain ⟨z,hz⟩ := retained ht lt l
    apply evalRange el (j x.1.val) z
    intro t
    rw [hz,show τ (j x.1.val) = a.map (π x.1.val) from congrFun comm _]
    exact ev (f x.1) (b x.2) t
  have back (z) : τ z ∈ Set.range v := by
    obtain ⟨g,i,hz,⟨y,hy⟩,⟨x,hx⟩⟩ := reps z
    have gy : Core.graphOn B.s y B.cut := by
      let s := ![y,B.cut]
      apply (graphFormulas B.s s 0 1 0).2.2.1.mp
      apply (sq.left (Core.functionGraph 0 1) s).mpr
      apply (graphFormulas a.B.s (π ∘ s) 0 1 0).2.2.1.mpr
      change Core.graphOn a.B.s (π y) (π B.cut)
      rw [hy,sq.cut]
      exact g.property
    have ix : B.r x B.support := by
      have r : B.r x B.support ↔ a.B.r (σ x) (σ B.support) :=
        sq.right (Core.mem (0 : Fin 2) 1) ![x,B.support]
      rw [r,hx,sq.support]
      exact i.property
    refine ⟨(⟨y,gy⟩,⟨x,ix⟩),?_⟩
    rw [hz]
    exact congrArg (a.repr ∘ name a.F a.rank)
      (Prod.ext (Subtype.ext hy) (Subtype.ext hx))
  obtain ⟨d,hd⟩ := factor _ _ _ onto inj ker forward back
  obtain ⟨c,_,hc,_⟩ := (laws H F ρ).embedding
  have iso : ∀ {n} (p : TupleForm n) s, Core.truth (edge F ρ) p s ↔
      Core.truth Z.S.r p (d ∘ s) := by
    intro n p s
    choose r hr using fun i => onto (s i)
    have e1 : name F ρ ∘ r = s := funext hr
    have e2 : v ∘ r = τ ∘ d ∘ s := funext fun i => by
      exact (hd (r i)).symm.trans (congrArg (τ ∘ d) (hr i))
    have t := moveTruth sq H a.fragment U V f b (fun _ => rfl) (fun _ => rfl) ρ a.rank p r
    rw [e1] at t
    have m : Core.truth (edge F ρ) p s ↔ Core.truth T.S.r p (v ∘ r) :=
      t.trans (a.iso p _)
    rw [e2] at m
    exact m.trans (el p (d ∘ s)).symm
  refine ⟨⟨B,br,bs,sq.source,e,F,useF,H,ρ,d,iso,c,hc⟩,rfl,rfl,?_⟩
  funext x
  apply inj
  let i : B.Lg := ⟨B.κ,B.lt⟩
  change τ (d (name F ρ (c x,i))) = τ (j x)
  rw [hd,show τ (j x) = a.map (π x) from congrFun comm _]
  apply congrArg a.repr
  apply (same a.fragment a.F a.rank _ _).mpr
  apply (eqIff a.fragment a.F _ _).mpr
  exact (bigTrue a.F).mono fun w _ =>
    (moveConstant sq f (fun _ => rfl) (c x) x (hc x) (w (b i))).trans
      (a.constant (π x) _).symm

end
end PC2D1.FND06.DescentUltrapower
