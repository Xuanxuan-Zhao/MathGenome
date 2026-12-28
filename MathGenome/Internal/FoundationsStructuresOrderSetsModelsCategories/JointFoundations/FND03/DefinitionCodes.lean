import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImaginaryTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DefinitionCodes

open FirstOrder Cardinal Filter Set
namespace JointFoundations.FND03.Imaginary.Transfer
open Sorted RealComparison
universe u v w t z
variable {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
  {κ : Cardinal.{w}} {A B : Set (Point L M)}
  {α : Type t} {τ : α → Kind L} {n : ℕ} {σ : Fin n → Kind L}
  {q : Global M τ}

lemma nonforking_mono (h : A ⊆ B) (hq : Nonforking κ A q) : Nonforking κ B q := by
  rintro θ ht ⟨d,m,ρ,ψ,c,dv,cover⟩
  refine hq θ ht ⟨d,m,ρ,ψ,c,fun i => ?_,cover⟩
  obtain ⟨I,o,inf,hi,s,l,hl,e,ind,bad⟩ := dv i
  refine ⟨I,o,inf,hi,s,l,hl,e,?_,bad⟩
  intro k x y hx hy
  exact reind (ind k x y hx hy)
    ⟨Sum.map (Set.inclusion h) id,by rintro (j|j) <;> rfl⟩
    (by rintro (j|j) <;> rfl) (by rintro (j|j) <;> rfl)

private lemma hom (amb : IsAmbient T M κ) : IsStronglyHomogeneous L M κ :=
  fun X g hg hx => amb.2.2.2.2 X (by simpa using hx) g hg

-- Use the decision lemma of model stationarity directly, so that the size
-- of the object variable set need not be bounded.
lemma modelDecision (amb : IsAmbient T M κ) (hs : Stable T)
    (hq : complete univ τ q) (nf : Nonforking κ A q)
    {N : Sorted.Model.{max u v,max u v,z} (signature L)}
    {f : Sorted.Map N (expansion L M)} (hf : Elementary f)
    (hb : HasCardinalLT (imageBase f) κ) (sub : A ⊆ imageBase f)
    (φ : Test τ σ) (b c : Tuple M σ)
    (ag : Agree (args (imageBase f) b) (args (imageBase f) c)) :
    Accepts q (locus φ b) ↔ Accepts q (locus φ c) := by
  obtain ⟨U,u⟩ := represent hq
  have ext : Extension κ (∅ : Set (Over (imageBase f) τ)) q :=
    ⟨hq,by simp [Extends],nonforking_mono sub nf⟩
  obtain ⟨V,hv⟩ := existsBased hf b
  have hv' : Based (imageBase f) c V :=
    ⟨hv.1,fun θ => (holds_region _ _).trans ((ag θ).symm.trans
      ((holds_region _ _).symm.trans (hv.2 θ)))⟩
  exact (accept_iff u φ b).trans ((reflectDecision amb hs hb ext u φ hv).trans
    ((reflectDecision amb hs hb ext u φ hv').symm.trans (accept_iff u φ c).symm))

private lemma decodeMap (p : Template L) (c : Code p M)
    (g : M ≃[L] M) (f : Sorted.Map (expansion L M) (expansion L M))
    (h : ∀ s (x : Fin (width s) → M), f s (pack s x) = pack s (g ∘ x))
    (x : Fin p.objects → M) :
    g ∘ x ∈ decode p (f (.classes p) c) ↔ x ∈ decode p c := by
  obtain ⟨y,rfl⟩ := code_surjective p c
  change g ∘ x ∈ decode p (f (.classes p) (pack (.classes p) y)) ↔ _
  refine (iff_of_eq (congrArg (fun d : Code p M => g ∘ x ∈ decode p d) (h (.classes p) y))).trans ?_
  change p.formula.Realize (Sum.elim (g ∘ x) (g ∘ y)) ↔ p.formula.Realize (Sum.elim x y)
  rw [show Sum.elim (g ∘ x) (g ∘ y) = g ∘ Sum.elim x y by funext i; cases i <;> rfl]
  exact g.toElementaryEmbedding.map_formula _ _

lemma codeInClosure (amb : IsAmbient T M κ) (hs : Stable T)
    (hk : lift.{w} (tau L) < lift.{max u v} κ) (ha : HasCardinalLT A κ)
    (hq : complete univ τ q) (nf : Nonforking κ A q) (φ : Test τ σ)
    (p : Template L) (e : Slots σ ≃ Fin p.objects) (c : Code p M)
    (hc : ∀ x, x ∈ decode p c ↔ Accepts q (locus φ (assemble σ (x ∘ e)))) :
    (⟨.classes p,c⟩ : Point L M) ∈ closure A := by
  apply (intersection hk amb.2.2.2.1 (hom amb) A ha _).mpr
  intro N f hf hn sub
  let B := imageBase f
  have hb : HasCardinalLT B κ := by
    let j : Element N → B := fun i => ⟨⟨_,f _ i.2⟩,i.2,rfl⟩
    apply hn.of_surjective j
    rintro ⟨⟨s,y⟩,x,h⟩
    exact ⟨⟨s,x⟩,Subtype.ext (congrArg (Sigma.mk s) h)⟩
  apply in_model hf (A := B) (fun _ h => h)
  by_contra bad
  obtain ⟨y,ag,out⟩ := avoid amb.2.2.2.1 hb bad
    (hasCardinalLT_of_finite Unit κ amb.2.2.1.le) (fun _ => c)
  obtain ⟨g,F,hF,_,packF,eq⟩ := homogeneous amb.2.2.2.1 (hom amb)
    ((hasCardinalLT_option_iff _ _ amb.2.2.1.le).mpr hb) _ _ ag
  have fy : F (.classes p) y = c := eq none
  have same (x : Fin p.objects → M) : x ∈ decode p y ↔ x ∈ decode p c := by
    have h := decodeMap p y g F packF x
    rw [fy,hc] at h
    refine h.symm.trans ((modelDecision amb hs hq nf hf hb sub φ _ _ ?_).symm.trans (hc x).symm)
    intro θ
    apply (elementary_apply _ hF _ θ).trans
    apply iff_of_eq
    apply congrArg (Holds _ θ)
    funext j
    cases j with
    | inl i => exact packF (σ i) (fun k => x (e ⟨i,k⟩))
    | inr a => exact eq (some a)
  apply out
  refine ⟨(),?_⟩
  change c = y
  obtain ⟨a,rfl⟩ := code_surjective p c
  obtain ⟨b,rfl⟩ := code_surjective p y
  exact Quotient.sound (fun x => (same x).symm)

theorem definitionCodes (amb : IsAmbient T M κ) (hs : Stable T)
    (hk : lift.{w} (tau L) < lift.{max u v} κ) {A : Set (Point L M)} (ha : HasCardinalLT A κ)
    {α : Type t} {τ : α → Kind L} {q : Global M τ}
    (hq : complete univ τ q) (nf : Nonforking κ A q)
    {n : ℕ} {σ : Fin n → Kind L} (φ : Test τ σ) :
    CodedOver A (fun b => Accepts q (locus φ b)) := by
  classical
  obtain ⟨U,u⟩ := represent hq
  obtain ⟨m,y,θ,hθ⟩ := traceReal amb hs U φ
  let e := Fintype.equivFin (Slots σ)
  let p : Template L := ⟨_,m,θ.relabel (Sum.map e id)⟩
  let c := project p (M := M) y
  have hc (x : Fin p.objects → M) :
      x ∈ decode p c ↔ Accepts q (locus φ (assemble σ (x ∘ e))) := by
    change (θ.relabel (Sum.map e id)).Realize (Sum.elim x y) ↔ _
    rw [Language.Formula.realize_relabel,show Sum.elim x y ∘ Sum.map e id =
      Sum.elim (x ∘ e) y by funext i; cases i <;> rfl]
    exact (hθ _).trans (accept_iff u _ _).symm
  have mem := codeInClosure amb hs hk ha hq nf φ p e c hc
  let B : Set (Point L M) := {⟨.classes p,c⟩}
  have hb := hasCardinalLT_of_finite B κ amb.2.2.1.le
  have inv (b d : Tuple M σ) (ag : Agree (args B b) (args B d)) :
      Accepts q (locus φ b) ↔ Accepts q (locus φ d) := by
    obtain ⟨g,F,_,_,packF,eq⟩ := homogeneous amb.2.2.2.1 (hom amb)
      ((hasCardinalLT_sum_iff _ _ _ amb.2.2.1.le).mpr
        ⟨hasCardinalLT_of_finite _ _ amb.2.2.1.le,hb⟩) _ _ ag
    have fix : F (.classes p) c = c := eq (.inr ⟨_,rfl⟩)
    obtain ⟨z,rfl⟩ := representatives σ b
    let x : Fin p.objects → M := z ∘ e.symm
    have ex : x ∘ e = z := funext fun i => congrArg z (e.symm_apply_apply i)
    have ed : assemble σ ((g ∘ x) ∘ e) = d := by
      rw [Function.comp_assoc,ex]
      exact funext fun i => (packF (σ i) (fun j => z ⟨i,j⟩)).symm.trans (eq (.inl i))
    have h := decodeMap p c g F packF x
    rw [fix,hc,hc,ex,ed] at h
    exact h.symm
  obtain ⟨ψ,hψ⟩ := definable (tracked amb hs U φ hb (params B)) (by
    intro b d ag
    exact (accept_iff u φ b).symm.trans ((inv b d ag).trans (accept_iff u φ d)))
  have h (b) : b ∈ region (A := B) (τ := σ) ψ ↔ Accepts q (locus φ b) :=
    (holds_region _ _).trans ((hψ b).trans (accept_iff u φ b).symm)
  obtain ⟨χ,hχ⟩ := weakenRegion (show B ⊆ closure A from singleton_subset_iff.mpr mem) ψ
  exact ⟨p,e,c,mem,hc,⟨ψ,h⟩,χ,fun b => by rw [hχ]; exact h b⟩

section Real
variable {D : Set M}

private lemma realLimit (r : (namedTheory L (univ : Set M)).CompleteType α) :
    ∃ U : Ultrafilter (α → M), ∀ θ, θ ∈ r ↔
      ∀ᶠ (a : α → M) in U.toFilter, θ ∈ (namedTheory L (univ : Set M)).typeOf a := by
  classical
  choose a ha using fun d : Finset r =>
    Stationarity.fullTrace r (d.image Subtype.val) (by
      intro θ h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact i.property)
  let U := (Ultrafilter.of (atTop : Filter (Finset r))).map (fun d => Subtype.val ∘ a d)
  have pos (θ) (h : θ ∈ r) : ∀ᶠ (x : α → M) in U.toFilter, θ ∈ (namedTheory L (univ : Set M)).typeOf x :=
    (eventual_mem (⟨θ,h⟩ : r)).mono fun d hd => ha d θ (Finset.mem_image.mpr ⟨_,hd,rfl⟩)
  refine ⟨U,fun θ => ⟨pos θ,fun h => ?_⟩⟩
  by_contra hn
  obtain ⟨x,hx,hneg⟩ := (h.and (pos _ ((r.not_mem_iff θ).mpr hn))).exists
  exact (Language.Theory.CompleteType.not_mem_iff _ _).mp hneg hx

private lemma pullRealRegion (θ : Over B (reals L α)) :
    ∃ (m : ℕ) (ψ : L.Formula (α ⊕ Fin m)) (y : Fin m → M),
      ∀ a : α → M, a ∈ region θ ↔ ψ.Realize (Sum.elim a y) := by
  obtain ⟨m,j,ψ,hψ⟩ := packFormula (M := M) (τ := reals L α) (ρ := sorts B) θ
  obtain ⟨z,hz⟩ := representatives _ (params B)
  refine ⟨m,ψ.relabel (Sum.map Sigma.fst id),z ∘ j,fun a => ?_⟩
  rw [Language.Formula.realize_relabel,show Sum.elim a (z ∘ j) ∘ Sum.map
    (Sigma.fst : Slots (reals L α) → α) id = Sum.elim (a ∘ Sigma.fst) (z ∘ j)
    by funext i; cases i <;> rfl,hψ,hz]
  exact holds_region θ a

private lemma realDivides {φ : Test (reals L α) σ} {b : Tuple M σ}
    (h : Divides κ (realBase L D) φ b) :
    RealComparison.Divides κ D φ b := by
  obtain ⟨I,o,inf,hi,s,l,hl,e,ind,bad⟩ := h
  refine ⟨I,o,inf,hi,s,l,hl,e,?_,bad⟩
  intro k x y hx hy
  let j : D → realBase L D := fun a => ⟨_,a,rfl⟩
  exact reind (ind k x y hx hy)
    ⟨Sum.map j id,by rintro (i|i) <;> rfl⟩
    (by rintro (i|i) <;> rfl) (by rintro (i|i) <;> rfl)

theorem realDefinitionCodes (amb : IsAmbient T M κ) (hs : Stable T)
    (hk : lift.{w} (tau L) < lift.{max u v} κ) {D : Set M} (ha : #D < κ) {α : Type t}
    (r : (namedTheory L (univ : Set M)).CompleteType α)
    (nf : ¬ TypeForksOver L κ D r)
    {n : ℕ} (φ : L.Formula (α ⊕ Fin n)) :
    CodedOver (realBase L D) (σ := reals L (Fin n))
      (fun b => instanceSentence φ (fun i => (⟨b i,mem_univ _⟩ : (univ : Set M))) ∈ r) := by
  obtain ⟨U,u⟩ := realLimit r
  let V : Ultrafilter (Tuple M (reals L α)) := U
  let p : Global M (reals L α) := {θ | region θ ∈ V}
  have hp : complete univ (reals L α) p := limitsComplete V id univ
  have hn : Nonforking κ (realBase L D) p := by
    rintro θ ht ⟨d,m,ρ,ψ,c,dv,cover⟩
    obtain ⟨k,χ,y,hy⟩ := pullRealRegion θ
    let b : Fin k → (univ : Set M) := fun i => ⟨y i,trivial⟩
    apply nf
    refine ⟨k,χ,b,(u _).mpr ?_,?_⟩
    · exact (show ∀ᶠ a in V, a ∈ region θ from ht).mono fun a h =>
        (Relative.mem χ b).mpr ((hy a).mp h)
    · choose l δ z hz using fun i =>
        dividingDisjunct amb.2.2.2.1 (hom amb) ha (realDivides (dv i))
      refine ⟨d,l,δ,z,fun i => (hz i).1,fun a h => ?_⟩
      obtain ⟨i,hi⟩ := cover a ((hy a).mpr h)
      exact ⟨i,((hz i).2 a).mp hi⟩
  have small : HasCardinalLT (realBase L D) κ := by
    apply ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr ha).of_surjective
      (fun a : D => (⟨_,a,rfl⟩ : realBase L D))
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  obtain ⟨ψ,hψ⟩ := upMatch (M := M) φ
  have eq : (fun b : Tuple M (reals L (Fin n)) =>
      instanceSentence φ (fun i => (⟨b i,mem_univ _⟩ : (univ : Set M))) ∈ r) =
      fun b => Accepts p (locus ψ b) := by
    funext b
    apply propext
    refine (u _).trans (Iff.trans ?_ (accept_iff (q := p) (U := V) (fun _ => Iff.rfl) ψ b).symm)
    exact eventually_congr (Eventually.of_forall fun a =>
      (Relative.mem φ _).trans (hψ a b))
  rw [eq]
  exact definitionCodes amb hs hk small hp hn ψ

end Real
end JointFoundations.FND03.Imaginary.Transfer
