import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LongExtract
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Partition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Indisc
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
import Mathlib.Data.Finset.Sort
import Mathlib.ModelTheory.Encoding

open Cardinal Order FirstOrder FirstOrder.Language Filter
universe u
namespace JointFoundations.FND03

private theorem thin {I C : Type u} [LinearOrder I] {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hc : #C ≤ μ) (n : ℕ) (hn : 0 < n)
    (f : {x : Fin n → I // StrictMono x} → C)
    (S : Set I) (hs : succ (finiteBeth μ (n-1)) ≤ #S) :
    ∃ (c : C) (H : Set I), H ⊆ S ∧ μ ≤ #H ∧
      ∀ x : {x : Fin n → I // StrictMono x}, Set.range x.val ⊆ H → f x = c := by
  classical
  let X := points (finiteBeth μ (n-1))
  obtain ⟨e⟩ := (Cardinal.le_def X S).mp ((mk_ord_toType _).le.trans hs)
  let a : X → I := fun i => e i
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  have card (t : Finset X) (ht : t.card = n) : (t.image a).card = n :=
    (Finset.card_image_of_injective _ ha).trans ht
  obtain ⟨K,c,hK,h⟩ := partition μ hμ n hn C hc fun t =>
    f ⟨_, ((t.val.image a).orderEmbOfFin (card _ t.property)).strictMono⟩
  refine ⟨c, a '' K, Set.image_subset_iff.mpr (fun i _ => (e i).property),
    by rw [mk_image_eq ha, hK]; exact le_succ _, ?_⟩
  intro x hx
  let t := Finset.univ.image x.val
  have sub : (t : Set I) ⊆ a '' K := by simpa [t] using hx
  obtain ⟨d,hd,he⟩ := Finset.subset_set_image_iff.mp sub
  have hcard : d.card = n := by
    rw [← Finset.card_image_of_injective d ha, he]
    simp [t, Finset.card_image_of_injective _ x.property.injective]
  refine Eq.trans (congrArg f (Subtype.ext ?_)) (h d hcard fun _ hi => hd hi)
  exact Finset.orderEmbOfFin_unique (card d hcard)
    (fun i => by rw [he]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) x.property

private theorem bethStep (κ : Cardinal.{u}) {a b : Ordinal.{u}} (h : a < b) :
    2 ^ bethFrom κ a ≤ bethFrom κ b := by
  conv_rhs => rw [bethFrom]
  exact le_max_of_le_right (le_ciSup bddAbove_of_small (⟨a,h⟩ : Set.Iio b))

private theorem bethBase (κ : Cardinal.{u}) (a : Ordinal.{u}) : κ ≤ bethFrom κ a := by
  rw [bethFrom]
  exact le_max_left _ _

private theorem room {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) {a : Ordinal.{u}}
    (ha : a < (succ κ).ord) (n : ℕ) :
    ∃ b < (succ κ).ord, succ (finiteBeth (bethFrom κ a) n) ≤ bethFrom κ b := by
  have lim := isSuccLimit_ord (hk.trans (le_succ _))
  induction n with
  | zero =>
    exact ⟨_, lim.succ_lt ha, succ_le_of_lt ((cantor _).trans_le (bethStep κ (lt_succ a)))⟩
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨_,lim.succ_lt (lim.succ_lt hb),succ_le_of_lt ?_⟩
    rw [finiteBeth, Function.iterate_succ_apply']
    exact (power_le_power_left two_ne_zero ((le_succ _).trans h)).trans_lt
      ((bethStep κ (lt_succ b)).trans_lt ((cantor _).trans_le (bethStep κ (lt_succ _))))

private structure Pool (κ : Cardinal.{u}) (I : Type u) where
  sets : Set (Set I)
  down : ∀ {H S}, H ⊆ S → S ∈ sets → H ∈ sets
  large : ∀ a < (succ κ).ord, ∃ S ∈ sets, bethFrom κ a ≤ #S

private theorem refinePool {I C : Type u} [LinearOrder I] {κ : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) (hc : #C ≤ κ) (n : ℕ) (hn : 0 < n)
    (f : {x : Fin n → I // StrictMono x} → C) (P : Pool κ I) :
    ∃ Q : Pool κ I, Q.sets ⊆ P.sets ∧ ∃ c, ∀ H ∈ Q.sets,
      ∀ x : {x : Fin n → I // StrictMono x}, Set.range x.val ⊆ H → f x = c := by
  classical
  let o := @Ordinal.ToType.mk (succ κ).ord
  have get (i : points κ) : ∃ (c : C) (H : Set I), H ∈ P.sets ∧
      bethFrom κ (o.symm i) ≤ #H ∧
      ∀ x : {x : Fin n → I // StrictMono x}, Set.range x.val ⊆ H → f x = c := by
    obtain ⟨b,hb,h⟩ := room hk (o.symm i).property (n-1)
    obtain ⟨S,hS,hs⟩ := P.large b hb
    obtain ⟨c,H,sub,hh,eq⟩ := thin (hk.trans (bethBase _ _)) (hc.trans (bethBase _ _))
      n hn f S (h.trans hs)
    exact ⟨c,H,P.down sub hS,hh,eq⟩
  choose g H hH size mono using get
  have he : #(points κ) = succ κ := mk_ord_toType _
  obtain ⟨c,hc'⟩ := infinite_pigeonhole g (by rw [he]; exact hk.trans (le_succ _))
    (by rw [he,(isRegular_succ hk).cof_ord]; exact hc.trans_lt (lt_succ _))
  let D : Set (Set I) := {S | S ∈ P.sets ∧ ∀ x : {x : Fin n → I // StrictMono x},
    Set.range x.val ⊆ S → f x = c}
  refine ⟨⟨D, fun sub h => ⟨P.down sub h.1,fun x hx => h.2 x (hx.trans sub)⟩, ?_⟩,
    fun _ h => h.1,c,fun _ h => h.2⟩
  intro a ha
  obtain ⟨i,hi,hi'⟩ : ∃ i, g i = c ∧ o ⟨a,ha⟩ ≤ i := by
    by_contra! h
    have sub : g ⁻¹' {c} ⊆ Set.Iio (o ⟨a,ha⟩) := fun i hi => h i hi
    have small := mk_Iio_lt (o ⟨a,ha⟩) (by rw [he]; exact (Ordinal.type_toType _).symm)
    exact ((mk_le_mk_of_subset sub).trans_lt small).ne hc'
  refine ⟨H i,⟨hH i, fun x hx => (mono i x hx).trans hi⟩,le_trans ?_ (size i)⟩
  have h : a ≤ (o.symm i).val := (o.le_symm_apply).mpr hi'
  rcases h.eq_or_lt with h|h
  · exact le_of_eq (congrArg _ h)
  · exact ((cantor _).trans_le (bethStep κ h)).le

private theorem coherent {I : Type u} [LinearOrder I] {κ : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) (hi : extractionLength κ ≤ #I)
    {C : ℕ → Type u} (hc : ∀ n, #(C n) ≤ κ)
    (f : ∀ n, {x : Fin n → I // StrictMono x} → C n) :
    ∃ a : ℕ → ℕ → I, ∀ n, ∃ x : Fin n → I, ∃ hx : StrictMono x,
      ∀ y : Fin n → ℕ, StrictMono y →
        ∀ᶠ d in atTop, ∃ h : StrictMono (a d ∘ y), f n ⟨a d ∘ y,h⟩ = f n ⟨x,hx⟩ := by
  classical
  let start : Pool κ I := {
    sets := Set.univ
    down := fun _ _ => trivial
    large := fun b hb => ⟨Set.univ,trivial,by
      rw [mk_univ]
      exact ((cantor _).trans_le (bethStep κ hb)).le.trans hi⟩ }
  choose nextP sub col hom using fun (n : ℕ) (P : Pool κ I) =>
    refinePool hk (hc (n+1)) (n+1) (Nat.succ_pos _) (f (n+1)) P
  let P : ℕ → Pool κ I := Nat.rec start nextP
  have anti : Antitone (fun n => (P n).sets) :=
    antitone_nat_of_succ_le (fun n => sub n (P n))
  have base : (0 : Ordinal.{u}) < (succ κ).ord :=
    (isSuccLimit_ord (hk.trans (le_succ _))).bot_lt
  have pick (d : ℕ) : ∃ (H : Set I), H ∈ (P d).sets ∧
      ∃ z : Fin d → I, StrictMono z ∧ Set.range z ⊆ H := by
    obtain ⟨H,hH,h⟩ := (P d).large 0 base
    have inf : H.Infinite := Set.infinite_coe_iff.mp
      (aleph0_le_mk_iff.mp (hk.trans ((bethBase _ _).trans h)))
    obtain ⟨t,ht,he⟩ := inf.exists_subset_card_eq d
    exact ⟨H,hH,_,(t.orderEmbOfFin he).strictMono,by rw [Finset.range_orderEmbOfFin]; exact ht⟩
  choose H hH z hz hr using pick
  let a := fun (d i : ℕ) => if h : i < d then z d ⟨i,h⟩ else z 1 0
  refine ⟨a,fun n => ⟨z n,hz n,?_⟩⟩
  intro y hy
  have ev : ∀ᶠ d : ℕ in atTop, ∀ i, y i < d :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  filter_upwards [ev,eventually_ge_atTop n] with d hd hnd
  let w : Fin n → Fin d := fun i => ⟨y i,hd i⟩
  have hw : StrictMono w := fun _ _ h => hy h
  have eq : a d ∘ y = z d ∘ w := funext fun i => dite_eq_left (hd i)
  rw [eq]
  refine ⟨(hz d).comp hw,?_⟩
  cases n with
  | zero => exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))
  | succ m =>
    exact (hom m (P m) (H d) (anti hnd (hH d)) _
      (Set.range_comp_subset_range w (z d) |>.trans (hr d))).trans
      (hom m (P m) _ (hH (m+1)) _ (hr _)).symm

variable (L : Language.{u,u}) {M : Type u} [L.Structure M] [Nonempty M]
  (A : Set M) {α I : Type u} [LinearOrder I] (s : I → α → M)

theorem listBound : ListBoundSpec L A s := by
  intro η hη
  let μ := max L.card ℵ₀ + #A + η
  have ht : max L.card ℵ₀ ≤ μ := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hu := (le_max_right _ _).trans ht
  refine ⟨hu.trans (cantor _).le,fun n => ?_⟩
  have hvar : #(Fin n × α) ≤ μ := by
    simp only [mk_prod,mk_fin,lift_natCast,lift_uzero]
    exact mul_le_of_le hu (natCast_lt_aleph0.le.trans hu) (hη.trans (le_add_left le_rfl))
  have hlang : L[[A]].card ≤ μ := by
    simp only [card_withConstants,lift_id]
    exact add_le_of_le hu ((le_max_left _ _).trans ht)
      ((le_add_left le_rfl).trans (le_add_right le_rfl))
  have hform : #(L[[A]].Formula (Fin n × α)) ≤ μ := by
    refine (mk_le_of_injective (f := fun φ : L[[A]].Formula (Fin n × α) =>
      (⟨0,φ⟩ : Σ k, L[[A]].BoundedFormula (Fin n × α) k)) (by
        intro a b h; exact eq_of_heq (Sigma.mk.inj h).2)).trans
          (BoundedFormula.card_le.trans ?_)
    simp only [lift_id]
    exact max_le hu (add_le_of_le hu hvar hlang)
  let g : listColors L A s n → Set (L[[A]].Formula (Fin n × α)) :=
    fun p => {φ | Formula.equivSentence φ ∈ p.val}
  have inj : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    apply SetLike.ext
    intro σ
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    exact Set.ext_iff.mp h φ
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_set]
  exact power_le_power_left two_ne_zero hform

/-- Take the ultralimit of the finite approximations. The same original
list witnesses all formulas at an arity, independently of the new indices. -/
theorem longExtract : LongExtractSpec L A s := by
  classical
  intro κ hk hi hc
  let f : ∀ n, {x : Fin n → I // StrictMono x} → listColors L A s n :=
    fun _ x => ⟨(namedTheory L A).typeOf (subtuple s x.val), x, rfl⟩
  obtain ⟨a,ha⟩ := coherent hk hi hc f
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let N := Filter.Product (U : Filter ℕ) (fun _ => M)
  let e : M ↪ₑ[L] N := {
    toFun := fun m => ((fun _ : ℕ => m) : N)
    map_formula' := by
      intro n φ v
      exact (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M)
        φ (fun i _ => v i)).trans eventually_const }
  let r : ℕ → α → N := fun i j => ((fun d => s (a d i) j) : N)
  refine ⟨N,inferInstance,inferInstance,e,r,?_⟩
  let := constantsOn.structure (fun b : A => e b.val)
  intro n
  obtain ⟨x,hx,h⟩ := ha n
  refine ⟨x,hx,?_⟩
  intro y hy φ
  let v : (A ⊕ (Fin n × α)) → ℕ → M :=
    Sum.elim (fun b _ => b.val) (fun p d => s (a d (y p.1)) p.2)
  have eq : Sum.elim (fun b : A => (L.con b : N)) (subtuple r y) =
      (fun j => (v j : N)) := by funext j; cases j <;> rfl
  change φ.Realize (subtuple r y) ↔ φ.Realize (subtuple s x)
  refine Iff.trans (show φ.Realize (subtuple r y) ↔ Formula.Realize
      (BoundedFormula.constantsVarsEquiv φ) (Sum.elim (fun b : A => (L.con b : N)) (subtuple r y))
      from BoundedFormula.realize_constantsVarsEquiv.symm) ?_
  rw [eq]
  refine Iff.trans (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M) _ v) ?_
  refine Iff.trans (eventually_congr ?_) eventually_const
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [h y hy] with d hd
  obtain ⟨hm,he⟩ := hd
  have hv : (fun j => v j d) = Sum.elim (fun b : A => (L.con b : M))
      (subtuple s (a d ∘ y)) := by funext j; cases j <;> rfl
  have ht : (namedTheory L A).typeOf (subtuple s (a d ∘ y)) =
      (namedTheory L A).typeOf (subtuple s x) := congrArg Subtype.val he
  rw [hv]
  refine Iff.trans (show _ ↔ φ.Realize (subtuple s (a d ∘ y)) from
    BoundedFormula.realize_constantsVarsEquiv) ?_
  exact (Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A)).symm.trans
    ((show Formula.equivSentence φ ∈ (namedTheory L A).typeOf (subtuple s (a d ∘ y)) ↔
      Formula.equivSentence φ ∈ (namedTheory L A).typeOf (subtuple s x) by rw [ht]).trans
        Theory.CompleteType.formula_mem_typeOf)

/-- In an ambient model realizing the relevant small types, the extracted
sequence can be taken in the original model itself. -/
theorem longExtractInModel (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (hi : extractionLength κ ≤ #I)
    (hc : ∀ n, #(listColors L A s n) ≤ κ)
    (sat : ∀ p : (namedTheory L A).CompleteType (ℕ × α),
      ∃ b : ℕ × α → M, (namedTheory L A).typeOf b = p) :
    ∃ r : ℕ → α → M, IsIndiscernibleOver L A r ∧
      ∀ n, ∃ x : Fin n → I, StrictMono x ∧ ∀ y : Fin n → ℕ, StrictMono y →
        (namedTheory L A).typeOf (subtuple r y) =
          (namedTheory L A).typeOf (subtuple s x) := by
  obtain ⟨N,st,ne,e,t,ht⟩ := longExtract L A s κ hk hi hc
  obtain ⟨p,hp⟩ := extensionTupleType e A (Function.uncurry t)
  obtain ⟨b,rfl⟩ := sat p
  let r := Function.curry b
  suffices h : ∀ n, ∃ x : Fin n → I, StrictMono x ∧ ∀ y : Fin n → ℕ, StrictMono y →
      (namedTheory L A).typeOf (subtuple r y) =
        (namedTheory L A).typeOf (subtuple s x) by
    refine ⟨r,?_,h⟩
    intro n y z hy hz
    obtain ⟨_,_,eq⟩ := h n
    exact (eq y hy).trans (eq z hz).symm
  let := constantsOn.structure (fun a : A => e a.val)
  intro n
  obtain ⟨x,hx,h⟩ := ht n
  refine ⟨x,hx,?_⟩
  intro y hy
  apply SetLike.ext
  intro σ
  obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
  let g := fun j : Fin n × α => (y j.1,j.2)
  have eq := hp (φ.relabel g)
  rw [Theory.CompleteType.formula_mem_typeOf,Formula.realize_relabel,
    Formula.realize_relabel] at eq
  rw [Theory.CompleteType.formula_mem_typeOf,Theory.CompleteType.formula_mem_typeOf]
  exact eq.trans (h y hy φ)

end JointFoundations.FND03
