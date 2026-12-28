import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SplitRank
import Mathlib.ModelTheory.Encoding
import Mathlib.Data.Finset.Sum

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w z
namespace JointFoundations.FND03
theorem stableExternalTrace {L : Language.{u,v}} {T : L.Theory} (hT : CompleteWithInfiniteModel T)
    (hs : Stable T) (M : Theory.ModelType.{u,v,w} T) (A : Set M) 
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (c : Fin m → N) :
    ∃ ψ : L[[A]].Formula (Fin n), ∀ b : Fin n → A,
      ψ.Realize (Subtype.val ∘ b) ↔ φ.Realize (Sum.elim c (e ∘ Subtype.val ∘ b)) := by
  classical
  let d : A → N := fun a => e a.val
  let P (θ : L.Formula (Fin m ⊕ A)) (a : Fin m → N) := θ.Realize (Sum.elim a d)
  let bad (k : ℕ) := ∃ θ, P θ c ∧ ¬ splitRankGE φ (P θ) k
  have ex : ∃ k, bad k := by
    have : N ⊨ T := (e.theory_model_iff T).mp inferInstance
    obtain ⟨k,hk⟩ := splitRankBound.{u,v,z} hT hs φ
    exact ⟨k, ⊤, Formula.realize_top.mpr trivial, hk (Theory.ModelType.of T N) _⟩
  obtain ⟨r,hr⟩ : ∃ r, Nat.find ex = r + 1 := by
    cases h : Nat.find ex with
    | succ r => exact ⟨r,rfl⟩
    | zero =>
      have hx := Nat.find_spec ex
      rw [h] at hx
      obtain ⟨θ,hθ,h0⟩ := hx
      exact (h0 (by rw [splitRankGE, Specs.JointFoundations.FND03.splitRankGE_value]
                    exact ⟨c,hθ⟩)).elim
  have high (θ) (ht : P θ c) : splitRankGE φ (P θ) r := by
    by_contra hn
    exact Nat.find_min ex (show r < Nat.find ex by omega) ⟨θ,ht,hn⟩
  have hx := Nat.find_spec ex
  rw [hr] at hx
  obtain ⟨θ,ht,low⟩ := hx
  let t : L.Formula (Fin m ⊕ (A ⊕ Fin n)) := θ.relabel (Sum.map id Sum.inl)
  let f : L.Formula (Fin m ⊕ (A ⊕ Fin n)) := φ.relabel (Sum.map id Sum.inr)
  obtain ⟨ψ,hψ⟩ := splitRankDefinable.{u,v,z,w} φ r (t ⊓ f)
  refine ⟨BoundedFormula.constantsVarsEquiv.symm ψ, fun b => ?_⟩
  let y := Sum.elim (Subtype.val : A → M) (Subtype.val ∘ b)
  refine (show Formula.Realize (BoundedFormula.constantsVarsEquiv.symm ψ : L[[A]].Formula (Fin n))
    (Subtype.val ∘ b) ↔ ψ.Realize y from variablesToNames _ default ψ).trans ?_
  rw [← e.map_formula, hψ]
  let F (a : Fin m → N) := φ.Realize (Sum.elim a (d ∘ b))
  have test (a : Fin m → N) :
      (t ⊓ f).Realize (Sum.elim a (e ∘ y)) ↔ P θ a ∧ F a := by
    unfold t f P F
    rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
    exact and_congr (iff_of_eq (congrArg θ.Realize (funext fun x => by cases x <;> rfl)))
      (iff_of_eq (congrArg φ.Realize (funext fun x => by cases x <;> rfl)))
  rw [funext fun a => propext (test a)]
  let g := φ.relabel (Sum.map id b)
  have hg (a) : P g a ↔ F a := by
    unfold P g F
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (funext fun x => by cases x <;> rfl))
  change _ ↔ F c
  constructor
  · intro pos
    by_contra hn
    apply low
    rw [splitRankGE, Specs.JointFoundations.FND03.splitRankGE_value]
    refine ⟨d ∘ b,pos,?_⟩
    have eq : P (θ ⊓ g.not) = fun a => P θ a ∧ ¬ F a := by
      funext a
      simp only [P, Formula.realize_inf, Formula.realize_not, show g.Realize (Sum.elim a d) ↔ F a from hg a]
    exact eq ▸ high (θ ⊓ g.not) (by rw [eq]; exact ⟨ht,hn⟩)
  · intro hp
    have eq : P (θ ⊓ g) = fun a => P θ a ∧ F a := by
      funext a
      exact propext (Formula.realize_inf.trans (and_congr Iff.rfl (hg a)))
    rw [← eq]
    exact high _ (by rw [eq]; exact ⟨ht,hp⟩)

private theorem realizeNamed {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {m : ℕ} (p : TypesOver L A m) :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (c : Fin m → N), ∀ χ : L.Formula (A ⊕ Fin m),
      Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm χ) ∈ p ↔
        χ.Realize (Sum.elim (fun a : A => e a.val) c) := by
  let s := Formula.equivSentence ⁻¹' p.toTheory
  have hs : IsPartialTypeOver L A s := by
    apply p.isMaximal.1.mono
    exact Set.union_subset p.subset (Set.image_preimage_subset _ _)
  obtain ⟨N,S,ne,e,c,hc⟩ := realizeFamily L (fun _ : Unit => A)
    (fun _ => Fin m) (fun _ => s) (fun _ => hs)
  obtain ⟨q,hq⟩ := extensionTupleType e A (c ())
  let := constantsOn.structure (fun b : A => e b.val)
  have sub (σ) (hσ : σ ∈ p) : σ ∈ q := by
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    exact (hq φ).mpr (hc () φ hσ)
  have eq : p = q := by
    refine SetLike.ext fun σ => ⟨sub σ,fun h => ?_⟩
    exact (p.mem_or_not_mem σ).resolve_right fun hn => (q.not_mem_iff σ).mp (sub _ hn) h
  refine ⟨N,S,ne,e,c (),fun χ => ?_⟩
  rw [eq,hq]
  exact variablesToNames _ default χ

theorem stableTypeDefinition {L : Language.{u,v}} {T : L.Theory} (hT : CompleteWithInfiniteModel T)
    (hs : Stable T) (M : Theory.ModelType.{u,v,w} T) (A : Set M) 
    {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (p : TypesOver L A m) :
    ∃ ψ : L[[A]].Formula (Fin n), ∀ b : Fin n → A,
      ψ.Realize (Subtype.val ∘ b) ↔ Formula.equivSentence (localInstance φ b) ∈ p := by
  obtain ⟨N,S,ne,e,c,hc⟩ := realizeNamed p
  obtain ⟨ψ,hψ⟩ := stableExternalTrace hT hs M A e φ c
  refine ⟨ψ,fun b => ?_⟩
  rw [hψ,localInstance,hc,Formula.realize_relabel]
  exact iff_of_eq (congrArg φ.Realize (funext fun x => by cases x <;> rfl))

private theorem formulaCount (L : Language.{u,v}) (α : Type w) (κ : Cardinal.{max u v w})
    (hk : lift.{w} (tau L) ≤ κ) (ha : lift.{max u v} #α ≤ κ) :
    #(L.Formula α) ≤ κ := by
  have hi : ℵ₀ ≤ κ := by simpa using (lift_le.{w}.mpr
    (show ℵ₀ ≤ tau L from le_max_right _ _)).trans hk
  have hl := (lift_le.{w}.mpr (show L.card ≤ tau L from le_max_left _ _)).trans hk
  let i : L.Formula α → Σ n, L.BoundedFormula α n := fun φ => ⟨0,φ⟩
  have inj : Function.Injective i := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  exact (mk_le_of_injective inj).trans (BoundedFormula.card_le.trans
    (max_le hi ((add_le_add ha hl).trans (Cardinal.add_eq_self hi).le)))

theorem stableLocalBound {L : Language.{u,v}} {T : L.Theory} (hT : CompleteWithInfiniteModel T)
    (hs : Stable T) (M : Theory.ModelType.{u,v,w} T) (A : Set M) (κ : Cardinal.{max u v w})
    (hk : lift.{w} (tau L) ≤ κ) (ha : lift.{max u v} #A ≤ κ) 
    {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) :
    lift.{max u v} #(localTypes φ A) ≤ κ := by
  classical
  let trace (ψ : L[[A]].Formula (Fin n)) := {b : Fin n → A | ψ.Realize (Subtype.val ∘ b)}
  have ex (s : localTypes φ A) : ∃ ψ, trace ψ = s.val := by
    obtain ⟨p,hp⟩ := s.property
    obtain ⟨ψ,hψ⟩ := stableTypeDefinition hT hs M A φ p
    exact ⟨ψ,(Set.ext hψ).trans hp⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    rw [← hf, ← hf,h]
  have h := lift_mk_le_lift_mk_of_injective
    (BoundedFormula.constantsVarsEquiv.injective.comp inj)
  have hi : ℵ₀ ≤ κ := by simpa using (lift_le.{w}.mpr
    (show ℵ₀ ≤ tau L from le_max_right _ _)).trans hk
  refine le_trans ?_ (formulaCount L (A ⊕ Fin n) κ hk ?_)
  · rw [lift_umax.{w,max u v},lift_id'.{w,max u v}] at h
    exact h
  · rw [mk_sum,lift_add]
    simp only [lift_uzero, mk_fin, lift_natCast]
    exact (add_le_add ha ((natCast_lt_aleph0 (n := n)).le.trans hi)).trans
      (Cardinal.add_eq_self hi).le

private theorem template {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {m : ℕ} (χ : L[[A]].Formula (Fin m)) :
    ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → A),
      ∀ p : TypesOver L A m, Formula.equivSentence χ ∈ p ↔
        Formula.equivSentence (localInstance φ b) ∈ p := by
  classical
  let t : L.Formula (A ⊕ Fin m) := BoundedFormula.constantsVarsEquiv χ
  let s := t.freeVarFinset.toLeft
  let n := Fintype.card s
  let i : s ≃ Fin n := Fintype.equivFin _
  let b : Fin n → A := fun j => (i.symm j).val
  let f : t.freeVarFinset → Fin m ⊕ Fin n
    | ⟨.inl a,h⟩ => .inr (i ⟨a,Finset.mem_toLeft.mpr h⟩)
    | ⟨.inr x,_⟩ => .inl x
  let φ : L.Formula (Fin m ⊕ Fin n) := t.restrictFreeVar f
  refine ⟨n,φ,b,fun p => ?_⟩
  obtain ⟨N,S,ne,e,c,hc⟩ := realizeNamed p
  have ht := hc t
  unfold t at ht
  rw [Equiv.symm_apply_apply] at ht
  rw [ht,localInstance,hc,Formula.realize_relabel]
  symm
  apply BoundedFormula.realize_restrictFreeVar
  rintro ⟨a|x,h⟩
  · simp [f,b]
  · rfl

private theorem templateCount (L : Language.{u,v}) (m : ℕ) :
    #(Σ n : ℕ, L.Formula (Fin m ⊕ Fin n)) ≤ tau L := by
  have hi : ℵ₀ ≤ tau L := le_max_right _ _
  rw [mk_sigma]
  refine (sum_le_lift_mk_mul_iSup _).trans ((mul_le_mul' ?_ ?_).trans
    (Cardinal.mul_eq_self hi).le)
  · simpa using hi
  · apply ciSup_le'
    intro n
    apply formulaCount
    · simp
    · exact (lift_le_aleph0.mpr (mk_le_aleph0_iff.mpr inferInstance)).trans hi

theorem stableTypeBound {L : Language.{u,v}} {T : L.Theory} (hT : CompleteWithInfiniteModel T)
    (hs : Stable T) (M : Theory.ModelType.{u,v,w} T) (A : Set M) (κ : Cardinal.{max u v w})
    (hk : lift.{w} (tau L) ≤ κ) (ha : lift.{max u v} #A ≤ κ) (m : ℕ) :
    #(TypesOver L A m) ≤ κ ^ lift.{w} (tau L) := by
  let I := Σ n : ℕ, L.Formula (Fin m ⊕ Fin n)
  let F (p : TypesOver L A m) (i : I) : localTypes i.2 A :=
    ⟨{b | Formula.equivSentence (localInstance i.2 b) ∈ p},p,rfl⟩
  have inj : Function.Injective F := by
    intro p q h
    apply SetLike.ext
    intro σ
    obtain ⟨χ,rfl⟩ := Formula.equivSentence.surjective σ
    obtain ⟨n,φ,b,hb⟩ := template (A := A) χ
    rw [hb,hb]
    exact Set.ext_iff.mp (congrArg Subtype.val (congrFun h ⟨n,φ⟩)) b
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_pi, ← lift_id'.{max u v,w} (Cardinal.prod _), lift_prod]
  refine (prod_le_prod _ (fun _ : I => κ)
    (fun i => stableLocalBound hT hs M A κ hk ha i.2)).trans ?_
  rw [prod_const, lift_id'.{max u v,w},lift_umax.{max u v,w}]
  have hi : ℵ₀ ≤ κ := by simpa using (lift_le.{w}.mpr
    (show ℵ₀ ≤ tau L from le_max_right _ _)).trans hk
  exact power_le_power_left (aleph0_pos.trans_le hi).ne' (lift_le.mpr (templateCount L m))

theorem stableOfPower {L : Language.{u,v}} {T : L.Theory} (hT : CompleteWithInfiniteModel T)
    (hs : Stable T) (κ : Cardinal.{w})
    (hk : lift.{w} (tau L) ≤ lift.{max u v} κ)
    (hp : lift.{max u v} κ ^ lift.{w} (tau L) = lift.{max u v} κ) :
    StabilityCardinal T κ := by
  refine ⟨hk, fun M A ha => ?_⟩
  have h := stableTypeBound hT hs M A (lift.{max u v} κ)
    (by rw [lift_umax.{max u v,w}]; exact hk)
    (by rw [lift_id'.{max u v,w}]; exact ha) 1
  rw [lift_umax.{max u v,w},hp] at h
  exact h

end JointFoundations.FND03
