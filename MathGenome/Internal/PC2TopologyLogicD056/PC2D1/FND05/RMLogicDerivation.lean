import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMLogicDerivation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.RMLogic.Derivation
open PC2D1.FND04 TwoSort RM Function FirstOrder
open TwoSort.Formula
open FOL.Formula (leafCode)
open FOL.SubProof
open private tid tcomp tcong liftSub shift consCode shiftLift relCons termCode evenLift
  from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
local notation "V" => Language.Term.var

theorem compose : Expected.compose := by
  rintro T U a h ⟨d⟩
  induction d with
  | premise s hs => exact h s hs
  | taut p f hp => exact ⟨.taut p f hp⟩
  | inst x a t b he => exact ⟨.inst x a t b he⟩
  | instSet u a v b he => exact ⟨.instSet u a v b he⟩
  | dist x a b he => exact ⟨.dist x a b he⟩
  | distSet x a b he => exact ⟨.distSet x a b he⟩
  | refl t => exact ⟨.refl t⟩
  | reflSet u => exact ⟨.reflSet u⟩
  | replace x a s t b c hb hc => exact ⟨.replace x a s t b c hb hc⟩
  | replaceSet x a s t b c hb hc => exact ⟨.replaceSet x a s t b c hb hc⟩
  | mp _ _ ih ik => exact ⟨.mp ih.some ik.some⟩
  | gen x _ ih => exact ⟨.gen x ih.some⟩
  | genSet x _ ih => exact ⟨.genSet x ih.some⟩

theorem weaken : Expected.weaken := by
  intro T U a h
  exact compose fun s hs => ⟨.premise s (h hs)⟩

theorem transfer : Expected.transfer := by
  intro T U A B h k l s hs
  refine compose (T := T ∪ A) ?_ (l s hs)
  rintro t (ht|ht)
  · exact ⟨.premise t (h ht)⟩
  · exact k t ht

theorem instantiate : Expected.instantiate := by
  rintro T a b x t ⟨d⟩ h
  exact ⟨.mp (.inst x a t b h) d⟩

theorem instantiateSet : Expected.instantiateSet := by
  rintro T a b u v ⟨d⟩ h
  exact ⟨.mp (.instSet u a v b h) d⟩

private theorem outside (s : Finset Nat) : ∃ y, y ∉ s :=
  ⟨s.sup id + 1, fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)⟩

theorem fresh : Expected.fresh := by
  intro a σ τ
  obtain ⟨u,h⟩ := outside ((a.subst σ τ).fs ∪ a.fs.image τ)
  simp at h
  exact ⟨u,h⟩

private theorem avoid (x : Nat) (s : Finset Nat) : binder x s ∉ s := by
  unfold binder
  split
  · exact fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
  · assumption

@[simp] private theorem updateId (x : Nat) : update id x x = (id : Nat → Nat) := by
  funext z
  by_cases h : z = x <;> simp [h]

private theorem unchanged (a : Formula) : a.subst V id = a := by
  induction a <;> simp_all [subst, binder, tid]

theorem specializeClosure : Expected.specializeClosure := by
  intro T a h
  have ns (l : List Nat) : Derives T (l.foldr Formula.all a) → Derives T a := by
    induction l with
    | nil => exact id
    | cons x l ih =>
      intro d
      apply ih
      apply instantiate x (V x) d
      simp [inst, FOL.single, unchanged, Alpha]
  have ss (b : Formula) (l : List Nat) : Derives T (l.foldr allSet b) → Derives T b := by
    induction l with
    | nil => exact id
    | cons x l ih =>
      intro d
      apply ih
      apply instantiateSet x x d
      simp [instSet, unchanged, Alpha]
  exact ns _ (ss _ _ h)

private def liftSet (τ : Nat → Nat) (n : Nat) :=
  if n % 2 = 0 then 2 * τ (n / 2) else n

private theorem shiftSet (τ : Nat → Nat) (n : Nat) :
    liftSet τ (shift n) = shift (liftSet τ n) := by
  by_cases h : n % 2 = 0 <;> simp [shift, liftSet, h]

private def graft (f : Nat → Tm) (g : Nat → Nat) : Formula → Formula
  | .equal s t => .equal (s.subst f) (t.subst f)
  | .setEq u v => .setEq (g u) (g v)
  | .mem t u => .mem (t.subst f) (g u)
  | .neg a => .neg (graft f g a)
  | .imp a b => .imp (graft f g a) (graft f g b)
  | .all x a => .all x (graft f g a)
  | .allSet u a => .allSet u (graft f g a)


private theorem code (a : Formula) (σ f : Nat → Tm) (τ g : Nat → Nat)
    (X Y U W : List Nat)
    (h : ∀ z ∈ a.fv, (σ z).relabel (leafCode Y) = liftSub f (leafCode X z))
    (k : ∀ z ∈ a.fs, leafCode W (τ z) = liftSet g (leafCode U z)) :
    (a.subst σ τ).alphaCode Y W = graft (liftSub f) (liftSet g) (a.alphaCode X U) := by
  induction a generalizing σ τ X Y U W with
  | equal s t =>
    simp only [subst,alphaCode,graft]
    rw [termCode s σ f X Y (fun z hz => h z (Finset.mem_union_left _ hz)),
        termCode t σ f X Y (fun z hz => h z (Finset.mem_union_right _ hz))]
  | setEq u v =>
    simp only [subst,alphaCode,graft]
    rw [k u (by simp [fs]), k v (by simp [fs])]
  | mem t u =>
    simp only [subst,alphaCode,graft]
    rw [termCode t σ f X Y h,k u (by simp [fs])]
  | neg a ih =>
    simp only [subst,alphaCode,graft,ih σ τ X Y U W h k]
  | imp a b ia ib =>
    simp only [subst,alphaCode,graft]
    rw [ia σ τ X Y U W (fun z hz => h z (Finset.mem_union_left _ hz))
        (fun z hz => k z (Finset.mem_union_left _ hz)),
        ib σ τ X Y U W (fun z hz => h z (Finset.mem_union_right _ hz))
        (fun z hz => k z (Finset.mem_union_right _ hz))]
  | all x a ih =>
    simp only [subst,alphaCode,graft]
    congr 1
    refine ih _ _ _ _ _ _ ?_ k
    intro z hz
    by_cases e : z = x
    · simp [e,leafCode,liftSub]
    have hm := Finset.mem_erase.mpr ⟨e,hz⟩
    have hy : binder x ((a.fv.erase x).biUnion fun i => (σ i).varFinset) ∉
        (σ z).varFinset := fun hp => avoid _ _ (Finset.mem_biUnion.mpr ⟨z,hm,hp⟩)
    rw [update_of_ne e,relCons _ _ _ hy,h z hm,consCode X e,shiftLift]
  | allSet u a ih =>
    simp only [subst,alphaCode,graft]
    congr 1
    refine ih _ _ _ _ _ _ h ?_
    intro z hz
    by_cases e : z = u
    · simp [e,leafCode,liftSet]
    have hm := Finset.mem_erase.mpr ⟨e,hz⟩
    have hy : τ z ≠ binder u ((a.fs.erase u).image τ) :=
      fun hp => avoid _ _ (Finset.mem_image.mpr ⟨z,hm,hp⟩)
    rw [update_of_ne e,consCode W hy,k z hm,consCode U e,shiftSet]

private theorem standard (a : Formula) (σ : Nat → Tm) (τ : Nat → Nat) :
    (a.subst σ τ).alphaCode [] [] = graft (liftSub σ) (liftSet τ) (a.alphaCode [] []) :=
  code a σ σ τ τ [] [] [] [] (fun z _ => (evenLift σ z).symm)
    (fun z _ => by simp [leafCode,liftSet])

theorem substCongr (a b : Formula) (σ f : Nat → Tm) (τ g : Nat → Nat)
    (e : a.Alpha b) (h : ∀ z ∈ a.fv, σ z = f z) (k : ∀ z ∈ a.fs, τ z = g z) :
    (a.subst σ τ).Alpha (b.subst f g) := by
  unfold Alpha at *
  rw [standard b, ← e]
  apply code
  · intro z hz
    rw [h z hz,evenLift]
  · intro z hz
    simp [k z hz,leafCode,liftSet]

private theorem graftComp (a : Formula) (σ f : Nat → Tm) (τ g : Nat → Nat) :
    graft f g (graft σ τ a) = graft (fun x => (σ x).subst f) (g ∘ τ) a := by
  induction a <;> simp_all [graft,tcomp]

theorem substComp (a : Formula) (σ : Nat → Tm) (τ : Nat → Nat)
    (f : Nat → Tm) (g : Nat → Nat) :
    ((a.subst σ τ).subst f g).Alpha (a.subst (fun x => (σ x).subst f) (g ∘ τ)) := by
  unfold Alpha
  rw [standard, standard, standard, graftComp]
  congr 1
  · funext n
    by_cases h : n % 2 = 0
    · have hn : n = leafCode [] (n/2) := by simp [leafCode]; omega
      rw [hn, evenLift, evenLift]
      exact (termCode (σ (n/2)) f f [] [] fun z _ => (evenLift f z).symm).symm
    · simp [liftSub,h]
  · funext n
    by_cases h : n % 2 = 0 <;> simp [liftSet,h]


private theorem alphaDerives {T : Theory} {a b : Formula}
    (d : Derives T a) (e : a.Alpha b) : Derives T b := by
  apply instantiate 0 (V 0) ⟨.gen 0 d.some⟩
  simpa [inst,FOL.single,unchanged] using e

/-- The two sorts can be instantiated at the same index independently. -/
private theorem pairStep {T : Theory} {a : Formula} (d : Derives T a)
    (x : Nat) (t : Tm) (v : Nat) :
    Derives T (a.subst (FOL.single x t) (update id x v)) := by
  have dn : Derives T (a.inst x t) :=
    instantiate x t ⟨.gen x d.some⟩ rfl
  apply instantiateSet x v ⟨.genSet x dn.some⟩
  simpa only [inst, instSet, tid, comp_id] using
    substComp a (FOL.single x t) id V (update id x v)

private theorem idleTerm (t : Tm) (y : Nat) (s : Tm) (h : y ∉ t.varFinset) :
    t.subst (FOL.single y s) = t := by
  refine (tcong t (τ := V) ?_).trans (tid t)
  intro z hz
  exact update_of_ne (fun (e : z = y) => h (e ▸ hz)) _ _

/-- Isolate one input under a temporary name in both sorts. After processing
the remaining inputs, none of their images mentions the temporary name. -/
private theorem finiteParameters {T : Theory} (S : Finset Nat) (a : Formula)
    (σ : Nat → Tm) (τ : Nat → Nat)
    (fixes : ∀ i ∉ S, σ i = V i ∧ τ i = i)
    (d : Derives T a) : Derives T (a.subst σ τ) := by
  induction S using Finset.induction_on generalizing a σ τ with
  | empty =>
    have h : σ = V := funext fun i => (fixes i (by simp)).1
    have k : τ = id := funext fun i => (fixes i (by simp)).2
    rwa [h,k,unchanged]
  | @insert x S _ ih =>
    obtain ⟨y,hy⟩ := outside ((insert x S) ∪
      ((a.fv.biUnion fun i => (σ i).varFinset) ∪ a.fs.image τ))
    rw [Finset.mem_union,not_or,Finset.mem_union,not_or] at hy
    have ne : y ≠ x := fun e => hy.1 (by simp [e])
    obtain ⟨yn,ys⟩ := fixes y hy.1
    let f := update σ x (V x)
    let g := update τ x x
    have hf : ∀ i ∉ S, f i = V i ∧ g i = i := by
      intro i hi
      by_cases e : i = x
      · simp [f,g,e]
      simpa [f,g,e] using fixes i (by simp [hi,e])
    have dr := pairStep d x (V y) y
    have dm := ih _ f g hf dr
    have dc := alphaDerives dm (substComp a (FOL.single x (V y)) (update id x y) f g)
    have df := pairStep dc y (σ x) (τ x)
    refine alphaDerives (alphaDerives df (substComp _ _ _ _ _)) ?_
    apply substCongr a a _ _ _ _ rfl
    · intro z hz
      by_cases e : z = x
      · simp [FOL.single,e,f,ne,yn]
      simp only [FOL.single,update_of_ne e,Language.Term.subst,f]
      exact idleTerm _ _ _ (fun hp => hy.2.1 (Finset.mem_biUnion.mpr ⟨z,hz,hp⟩))
    · intro z hz
      by_cases e : z = x
      · simp [e,g,ne,ys]
      have nz : τ z ≠ y := fun hp => hy.2.2 (Finset.mem_image.mpr ⟨z,hz,hp⟩)
      simp [g,e,nz]

theorem parameters : Expected.parameters := by
  intro T a σ τ d
  let S := a.fv ∪ a.fs
  let f : Nat → Tm := fun i => if i ∈ S then σ i else V i
  let g : Nat → Nat := fun i => if i ∈ S then τ i else i
  refine alphaDerives (finiteParameters S a f g ?_ d) (substCongr a a f σ g τ rfl ?_ ?_)
  · intro i hi
    simp [f,g,hi]
  · intro i hi
    simp [f,S,hi]
  · intro i hi
    simp [g,S,hi]

end PC2D1.FND05.RMLogic.Derivation
