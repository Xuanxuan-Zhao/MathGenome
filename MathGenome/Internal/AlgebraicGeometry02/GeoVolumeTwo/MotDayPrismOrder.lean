import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayPrismOrder
import Mathlib.Data.Finset.Sort
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Ordered
open Mot
variable {n m l : ℕ}

/-- Inert arrows enumerated in the order inherited from their source. -/
def Projection (f : Fin n → Option (Fin m)) : Prop :=
  ∃ e : Fin m ↪o Fin n, ∀ i j, f i = some j ↔ e j = i

def Total (f : Fin n → Option (Fin m)) : Prop :=
  ∀ i, ∃ j, f i = some j

lemma unary (i : Fin n) : Projection (inert n i) := by
  let e : Fin 1 ↪o Fin n := OrderEmbedding.ofStrictMono (fun _ => i)
    (fun a b h => (h.ne (Subsingleton.elim a b)).elim)
  refine ⟨e, fun a b => ?_⟩
  change (if a = i then some (0 : Fin 1) else none) = some b ↔ i = a
  rw [Subsingleton.elim b 0]
  simp [eq_comm]

lemma Projection.comp {f : Fin n → Option (Fin m)} {g : Fin m → Option (Fin l)}
    (hf : Projection f) (hg : Projection g) : Projection (fun i => (f i).bind g) := by
  obtain ⟨e,E⟩ := hf
  obtain ⟨d,D⟩ := hg
  refine ⟨d.trans e,fun i j => ?_⟩
  change (f i).bind g = some j ↔ e (d j) = i
  rw [← E]
  cases f i with
  | none => simp
  | some a => simp [D,eq_comm]

def support (f : Fin n → Option (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (f i).isSome

def erase (s : Finset (Fin n)) : Fin n → Option (Fin s.card) :=
  fun i => if h : i ∈ s then some ((s.orderIsoOfFin rfl).symm ⟨i,h⟩) else none

lemma erase_projection (s : Finset (Fin n)) : Projection (erase s) := by
  refine ⟨s.orderEmbOfFin rfl, fun i j => ?_⟩
  unfold erase
  split
  · next h =>
    rw [Option.some.injEq,OrderIso.symm_apply_eq]
    exact ⟨fun w => (congrArg Subtype.val w).symm, fun w => Subtype.ext w.symm⟩
  · next h =>
    exact iff_of_false (by simp) (fun w => h (w ▸ s.orderEmbOfFin_mem rfl j))

lemma factor (f : Fin n → Option (Fin m)) :
    ∃ g : Fin (support f).card → Option (Fin m), Total g ∧
      f = fun i => (erase (support f) i).bind g := by
  let s := support f
  let e := s.orderIsoOfFin rfl
  refine ⟨fun j => f (e j).val, fun j => ?_,?_⟩
  · have h := (Finset.mem_filter.mp (e j).property).2
    exact Option.isSome_iff_exists.mp h
  · funext i
    change f i = (erase s i).bind (fun j => f (e j).val)
    unfold erase
    split
    · next h =>
      change f i = f (e (e.symm ⟨i,h⟩)).val
      rw [OrderIso.apply_symm_apply]
    · next h =>
      simp [s,support] at h
      exact h

lemma support_factor {f : Fin n → Option (Fin m)} {g : Fin m → Option (Fin l)}
    (hg : Total g) : support (fun i => (f i).bind g) = support f := by
  ext i
  simp only [support,Finset.mem_filter]
  cases f i with
  | none => rfl
  | some j =>
    obtain ⟨a,h⟩ := hg j
    simp [h]

lemma Projection.canonical {f : Fin n → Option (Fin m)} (hf : Projection f) :
    ∃ h : (support f).card = m, ∀ i j, f i = some j ↔ (support f).orderEmbOfFin h j = i := by
  obtain ⟨e,E⟩ := hf
  have w : support f = Finset.univ.image e := by
    ext i
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,Option.isSome_iff_exists,
      Finset.mem_image,E]
  have h : (support f).card = m := by
    rw [w, Finset.card_image_of_injective _ e.injective,Finset.card_univ,Fintype.card_fin]
  refine ⟨h,?_⟩
  have he : e = (support f).orderEmbOfFin h :=
    Finset.orderEmbOfFin_unique' h (fun j => by rw [w]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [← he]
  exact E


lemma Projection.identity : Projection (some : Fin n → Option (Fin n)) :=
  ⟨(OrderIso.refl _).toOrderEmbedding, fun i j => by change some i = some j ↔ j = i; simp [eq_comm]⟩

lemma Projection.same {f g : Fin n → Option (Fin m)} (hf : Projection f)
    (hg : Projection g) (e : support f = support g) : f = g := by
  obtain ⟨h,E⟩ := hf.canonical
  obtain ⟨k,D⟩ := hg.canonical
  have w : (support f).orderEmbOfFin h = (support g).orderEmbOfFin k :=
    Finset.orderEmbOfFin_unique' k (fun j => e ▸ (support f).orderEmbOfFin_mem h j)
  funext i
  have q (j : Fin m) : f i = some j ↔ g i = some j := by rw [E,D,w]
  cases a : f i with
  | some j => exact ((q j).mp a).symm
  | none =>
    cases b : g i with
    | none => rfl
    | some j => exact a.symm.trans ((q j).mpr b)

lemma Projection.total {f : Fin n → Option (Fin m)} (hf : Projection f) (ht : Total f) :
    n = m ∧ HEq f (some : Fin n → Option (Fin n)) := by
  have h : support f = Finset.univ := by
    ext i
    simp [support,Option.isSome_iff_exists,ht i]
  have e := hf.canonical.choose
  rw [h,Finset.card_univ,Fintype.card_fin] at e
  subst m
  exact ⟨rfl,heq_of_eq (hf.same Projection.identity (by rw [h]; simp [support]))⟩

/-- A sorted projection followed by a total arrow is the unique such
factorization. In particular deleting the inserted vertex recovers the
indexing object of the original horn. -/
lemma unique {f : Fin n → Option (Fin m)} {g : Fin m → Option (Fin l)}
    (hf : Projection f) (hg : Total g) :
    let a := fun i => (f i).bind g
    (support a).card = m ∧ HEq (erase (support a)) f := by
  dsimp only
  rw [support_factor hg]
  have e := hf.canonical.choose
  suffices ∀ (s : Finset (Fin n)) (k : ℕ) (h : s.card = k) (p : Fin n → Option (Fin k)),
      Projection p → support p = s → HEq (erase s) p from
    ⟨e,this _ _ e f hf rfl⟩
  intro s k h p hp eq
  subst k
  apply heq_of_eq
  apply (erase_projection s).same hp
  rw [eq]
  ext i
  by_cases hi : i ∈ s <;> simp [support,erase,hi]

open Classical in
def weight (f : Fin n → Option (Fin m)) : ℕ := if Projection f then 0 else 1

lemma weight_comp (f : Fin n → Option (Fin m)) (g : Fin m → Option (Fin l)) :
    weight (fun i => (f i).bind g) ≤ weight f + weight g := by
  unfold weight
  split_ifs <;> first | omega | exact False.elim (by solve_by_elim [Projection.comp])

lemma weight_factor {f : Fin n → Option (Fin m)} {g : Fin m → Option (Fin l)}
    (hf : Projection f) (hg : Total g) :
    weight (fun i => (f i).bind g) = weight g := by
  by_cases h : Projection (fun i => (f i).bind g)
  · have e := h.canonical.choose
    rw [support_factor hg, hf.canonical.choose] at e
    subst l
    have eq := h.same hf (support_factor hg)
    obtain ⟨d,D⟩ := hf
    have ge : g = some := by
      funext i
      have u := congrFun eq (d i)
      rw [(D _ i).mpr rfl] at u
      exact u
    rw [weight,ite_eq_left h,weight,ite_eq_left (ge.symm ▸ Projection.identity)]
  · have k : ¬ Projection g := fun p => h (hf.comp p)
    simp [weight,h,k]

end GeoVolumeTwo.MotDay.Restriction.Ordered

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot Mot.Day Transitions SSet
/-!
A block consists of a single lower cell and all its upper cells. It can have
any finite number of upper cells, including zero. We order the blocks first
by lower dimension and then by a bounded score. A degenerate face of an
upper cell automatically belongs to a smaller dimension block.

The local relation in Blocks is defined directly by inspecting the upper
chain. Data.recover proves that the resulting rank creates no additional
incidences. This permits us to check exhaustiveness before assigning ranks.
-/
namespace Matching

abbrev Cell (n : ℕ) := Prism.{v}.nonDegenerate n
def Mixed {n : ℕ} (b : Cell.{v} n) : Prop := b.val.1 ∉ Λ[2,0].obj _

lemma noVertex (b : Cell.{v} 0) : ¬ Mixed b := by
  intro h
  have req (q : Fin 3) (ne : q ≠ 0) : b.val.1 0 = q := by
    have mem : q ∈ Set.range b.val.1 := by
      by_contra nh
      exact h ((mem_horn_iff_notMem_range _ _).mpr ⟨q,ne,nh⟩)
    obtain ⟨t,ht⟩ := mem
    fin_cases t; exact ht
  exact (by decide : (1 : Fin 3) ≠ 2) ((req 1 (by decide)).symm.trans (req 2 (by decide)))

/-- Only inspect full-dimensional, mixed, lower faces at the local step. -/
structure Data where
  low : ∀ {n}, Cell.{v} n → Prop
  link : ∀ {n}, Cell.{v} n → Cell.{v} (n+1) → Fin (n+2) → Prop
  score : ∀ {n}, Cell.{v} n → ℕ
  bound : ℕ → ℕ
  bounded : ∀ {n} (b : Cell n), score b < bound n
  valid : ∀ {n} {b : Cell n} {c i}, link b c i →
    Mixed b ∧ low b ∧ Mixed c ∧ ¬low c ∧ Prism.δ i c.val = b.val
  cover : ∀ {n} (c : Cell (n+1)), Mixed c → ¬low c → ∃ b i, link b c i
  earlier : ∀ {n} {b : Cell n} {c i}, link b c i → ∀ j, j ≠ i →
    ∀ a : Cell n, Prism.δ j c.val = a.val → Mixed a → low a → score a < score b

namespace Data
variable (D : Data.{v}) {m n : ℕ}

def start (D : Data.{v}) : ℕ → ℕ
  | 0 => 1
  | k+1 => start D k + D.bound k

lemma start_mono : Monotone D.start :=
  monotone_nat_of_le_succ fun k => by rw [start]; omega

def level (b : Cell.{v} n) := D.start n + D.score b

lemma level_pos (b : Cell.{v} n) : 0 < D.level b := by
  have h := D.start_mono (Nat.zero_le n)
  rw [start] at h
  unfold level
  omega

lemma level_lt (a : Cell.{v} m) (b : Cell.{v} n) (h : m < n) :
    D.level a < D.level b := by
  have e := D.start_mono (show m+1 ≤ n from h)
  rw [start] at e
  have := D.bounded a
  unfold level
  omega

lemma unique {b a : Cell.{v} n} {c i j} (h : D.link b c i) (k : D.link a c j) :
    a = b ∧ j = i := by
  obtain ⟨hb,lb,_,_,eb⟩ := D.valid h
  obtain ⟨ha,la,_,_,ea⟩ := D.valid k
  by_cases e : j = i
  · subst j
    exact ⟨Subtype.ext (ea.symm.trans eb),rfl⟩
  exact False.elim ((D.earlier h j e a ea ha la).not_ge
    (D.earlier k i (Ne.symm e) b eb hb lb).le)

open Classical in
def rank (D : Data.{v}) : Rank Prism.{v}
  | 0, _ => 0
  | _+1, c => if Mixed c then
    if h : ∃ b, ∃ i, D.link b c i then D.level h.choose else D.level c
    else 0

lemma zero (b : Cell.{v} n) : D.rank n b = 0 ↔ b.val.1 ∈ Λ[2,0].obj _ := by
  cases n with
  | zero => exact iff_of_true rfl (Classical.byContradiction (noVertex b))
  | succ n =>
    rw [rank]
    split
    · next h =>
      refine iff_of_false ?_ h
      split <;> exact (D.level_pos _).ne'
    · next h => exact iff_of_true rfl (Classical.byContradiction h)

lemma rank_link {b : Cell.{v} n} {c i} (h : D.link b c i) :
    D.rank _ c = D.level b := by
  have ex : ∃ a, ∃ j, D.link a c j := ⟨b,i,h⟩
  rw [rank, ite_eq_left (D.valid h).2.2.1, dite_eq_left ex]
  obtain ⟨j,hj⟩ := ex.choose_spec
  rw [(D.unique h hj).1]

lemma rank_low {b : Cell.{v} n} (h : Mixed b) (l : D.low b) :
    D.rank _ b = D.level b := by
  cases n with
  | zero => exact (noVertex b h).elim
  | succ n =>
    rw [rank,ite_eq_left h,dite_eq_right]
    rintro ⟨a,i,e⟩
    exact (D.valid e).2.2.2.1 l

lemma bound_rank (b : Cell.{v} n) : D.rank _ b ≤ D.level b := by
  by_cases h : Mixed b
  · by_cases l : D.low b
    · exact (D.rank_low h l).le
    cases n with
    | zero => exact (noVertex b h).elim
    | succ n =>
      obtain ⟨a,i,w⟩ := D.cover b h l
      rw [D.rank_link w]
      exact (D.level_lt a b (by omega)).le
  rw [(D.zero b).mpr (Classical.byContradiction h)]
  exact Nat.zero_le _

lemma strict {b : Cell.{v} n} {c i} (h : D.link b c i) (j) (hj : j ≠ i)
    (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : Cell.{v} m)
    (e : Prism.δ j c.val = Prism.map f.op z.val) : D.rank _ z < D.level b := by
  rcases (SimplexCategory.le_of_epi f).lt_or_eq with lt|rfl
  · exact (D.bound_rank z).trans_lt (D.level_lt z b lt)
  rw [SimplexCategory.eq_id_of_epi f, op_id, Prism.map_id] at e
  by_cases hz : Mixed z
  · by_cases l : D.low z
    · rw [D.rank_low hz l]
      exact Nat.add_lt_add_left (D.earlier h j hj z e hz l) _
    cases m with
    | zero => exact (noVertex z hz).elim
    | succ m =>
      obtain ⟨a,k,u⟩ := D.cover z hz l
      rw [D.rank_link u]
      exact D.level_lt a b (by omega)
  rw [(D.zero z).mpr (Classical.byContradiction hz)]
  exact D.level_pos _

lemma incident {b : Cell.{v} n} {c i} (h : D.link b c i) :
    Incidence D.rank (D.rank _ b) b c i := by
  obtain ⟨hb,l,_,_,e⟩ := D.valid h
  rw [D.rank_low hb l]
  refine ⟨D.rank_link h,e,fun j hj => ?_⟩
  obtain ⟨m,f,hf,z,w⟩ := Prism.exists_nonDegenerate (Prism.δ j c.val)
  exact ⟨m,f,hf,z,w,D.strict h j hj f z w⟩

lemma low_lt {c : Cell.{v} (n+1)} (hc : Mixed c) (l : D.low c)
    (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : Cell.{v} m) : D.rank _ z < D.rank _ c := by
  rw [D.rank_low hc l]
  exact (D.bound_rank z).trans_lt (D.level_lt z c (Nat.lt_succ_of_le
    (SimplexCategory.le_of_epi f)))

lemma recover {b : Cell.{v} n} (hb : Mixed b) {c i}
    (w : Incidence D.rank (D.rank _ b) b c i) : D.link b c i := by
  have hc : Mixed c := fun h => hb ((D.zero b).mp (w.rank.symm.trans ((D.zero c).mpr h)))
  have l : ¬D.low c := fun l => (D.low_lt hc l (𝟙 ⦋n⦌) b).ne w.rank.symm
  obtain ⟨a,j,h⟩ := D.cover c hc l
  have e : Prism.δ i c.val = Prism.map (𝟙 ⦋n⦌).op b.val := by rw [w.face, op_id, Prism.map_id]; rfl
  have ij : i = j := by
    by_contra ne
    exact (D.strict h i ne (𝟙 _) b e).ne (w.rank.symm.trans (D.rank_link h))
  subst j
  have ab : a = b := Subtype.ext ((D.valid h).2.2.2.2.symm.trans w.face)
  exact ab ▸ h

lemma decreasing : Decreasing D.rank := by
  intro n c j m f hf z e
  by_cases hc : Mixed c
  · by_cases l : D.low c
    · exact (D.low_lt hc l f z).le
    obtain ⟨b,i,h⟩ := D.cover c hc l
    rw [D.rank_link h]
    by_cases ji : j = i
    · subst j
      rw [(D.valid h).2.2.2.2] at e
      have u : b.val = Prism.map (𝟙 ⦋n⦌).op b.val := by rw [op_id, Prism.map_id]; rfl
      obtain rfl := Prism.unique_nonDegenerate_dim _ _ b u f z e
      obtain rfl := Prism.unique_nonDegenerate_simplex _ _ b u f z e
      exact D.bound_rank b
    exact (D.strict h j ji f z e).le
  suffices z.val.1 ∈ Λ[2,0].obj _ by rw [(D.zero z).mpr this]; exact Nat.zero_le _
  obtain ⟨q,nq,miss⟩ := (mem_horn_iff_notMem_range c.val.1 0).mp
    (Classical.byContradiction hc)
  refine (mem_horn_iff_notMem_range _ _).mpr ⟨q,nq,?_⟩
  rintro ⟨l,rfl⟩
  obtain ⟨a,rfl⟩ := (SimplexCategory.epi_iff_surjective.mp hf) l
  exact miss ⟨(SimplexCategory.δ j).toOrderHom a,congrArg (fun x => x.1 a) e⟩
structure Outputs {n : ℕ} (b : Prism.nonDegenerate n) where
  cell : Fin (b.val.2.obj (Fin.last n)).size → Prism.nonDegenerate (n+1)
  incident : ∀ o, D.link b (cell o) (Fin.last _)
  exhaustive : ∀ c i, D.link b c i → ∃ o, c = cell o ∧ i = Fin.last _
  finalTime : ∀ o, (cell o).val.1 (Fin.last _) = 2
  projection : ∀ o, base.map (stdSimplex.objEquiv
    (stdSimplex.edge.{v+1} (n+1) (Fin.last n).castSucc (Fin.last _) (Fin.le_last _))).op
      (cell o).val.2 = (nerve.edgeMk (x := (⟨(b.val.2.obj (Fin.last n)).size⟩ : PointedArity.{v+1})) (y := ⟨1⟩) (inert.{v+1} _ o)).edge

def Shapes : Prop :=
  ∀ {n} (b : Cell.{v} (n+2)), Mixed b → D.low b →
    Nonempty (D.Outputs b) ∨
    ∃ c i, D.link b c i ∧ (∀ c' i', D.link b c' i' → c' = c ∧ i' = i) ∧ SingleHorn c.val i

def order (s : D.Shapes) : PrismOrder.{v} where
  rank := D.rank
  lower := fun _ b => Mixed b ∧ D.low b
  decreasing := D.decreasing
  zero := fun _ b => D.zero b
  boundary := by
    rintro n b ⟨h,l⟩ i
    obtain ⟨m,f,hf,z,w⟩ := Prism.exists_nonDegenerate (Prism.δ i b.val)
    exact ⟨m,f,hf,z,w,D.low_lt h l f z⟩
  upper := by
    intro n c p u
    have h : Mixed c := fun t => p ((D.zero c).mpr t)
    obtain ⟨b,i,w⟩ := D.cover c h (fun l => u ⟨h,l⟩)
    obtain ⟨hb,lb,_⟩ := D.valid w
    exact ⟨b,i,(D.incident w).rank.symm,⟨hb,lb⟩,by rw [(D.incident w).rank]; exact D.incident w⟩
  shape := by
    rintro n b _ ⟨hb,lb⟩
    rcases s b hb lb with ⟨⟨A⟩⟩|⟨c,i,w,t,x⟩
    · exact Or.inl ⟨⟨A.cell,fun o => D.incident (A.incident o),
        fun c i u => A.exhaustive c i (D.recover hb u),A.finalTime,A.projection⟩⟩
    · exact Or.inr ⟨c,i,D.incident w,fun a j u => t a j (D.recover hb u),x⟩

end Data

namespace TerminalStep
variable {n : ℕ}
open ComposableArrows
variable {C : Type u} [Category.{v} C]

def edgeAt (F : ComposableArrows C n) (i : Fin n) : ComposableArrows C 1 :=
  mk₁ (F.map (homOfLE i.castSucc_le_succ))

lemma edges_ext {F G : ComposableArrows C n} (h : ∀ i, F.obj i = G.obj i)
    (e : ∀ i, edgeAt F i = edgeAt G i) : F = G := by
  apply ComposableArrows.ext h
  intro i hi
  have w := e ⟨i,hi⟩
  have t : ∀ {a b c d : C} (f : a ⟶ b) (g : c ⟶ d), mk₁ f = mk₁ g →
      ∀ (ha : a = c) (hb : b = d), f = eqToHom ha ≫ g ≫ eqToHom hb.symm := by
    rintro a b c d f g eq rfl rfl
    have aux (x y : ComposableArrows C 1) (e : x = y) : HEq x.hom y.hom := by subst y; rfl
    have t : f = g := eq_of_heq (aux _ _ eq)
    simp [t]
  exact t _ _ w (h _) (h _)

def initChain (F : ComposableArrows C (n+1)) : ComposableArrows C n :=
  (@Fin.castSuccOrderEmb (n+1)).monotone.functor ⋙ F

lemma init_eq (F : ComposableArrows C (n+1)) :
    (nerve C).δ (Fin.last _) F = initChain F := by
  have e : (SimplexCategory.δ (Fin.last (n+1))).toOrderHom =
      (@Fin.castSuccOrderEmb (n+1)).toOrderHom := by
    apply DFunLike.ext; intro i
    exact congrFun Fin.succAbove_last i
  change (SimplexCategory.δ (Fin.last (n+1))).toOrderHom.monotone.functor ⋙ F = _
  rw [e]
  rfl

lemma extend (F : ComposableArrows C n) {Y : C} (f : F.obj (Fin.last _) ⟶ Y) :
    ∃ G : ComposableArrows C (n+1), initChain G = F ∧ edgeAt G (Fin.last _) = mk₁ f := by
  let a : Fin (n+2) → C := Fin.lastCases Y F.obj
  have ac (i : Fin (n+1)) : a i.castSucc = F.obj i := Fin.lastCases_castSucc _
  have al : a (Fin.last _) = Y := Fin.lastCases_last
  have w (i : Fin (n+1)) : ∃ g : a i.castSucc ⟶ a i.succ,
      mk₁ g = Fin.lastCases (mk₁ f) (edgeAt F) i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,ac,al,Fin.lastCases_last]
      exact ⟨f,rfl⟩
    | cast i =>
      rw [Fin.succ_castSucc,ac,ac,Fin.lastCases_castSucc]
      exact ⟨_,rfl⟩
  choose g hg using w
  let G := mkOfObjOfMapSucc a g
  have h (i : Fin (n+1)) : edgeAt G i = Fin.lastCases (mk₁ f) (edgeAt F) i := by
    unfold edgeAt G
    change mk₁ ((mkOfObjOfMapSucc a g).map' i.val (i.val+1) (by omega) i.isLt) = _
    rw [mkOfObjOfMapSucc_map_succ a g i.val i.isLt]
    exact hg i
  refine ⟨G,edges_ext (F := initChain G) (G := F) ac (fun i => ?_), (h _).trans Fin.lastCases_last⟩
  exact (h i.castSucc).trans (Fin.lastCases_castSucc i)

lemma extend_unique {F G : ComposableArrows C (n+1)}
    (a : initChain F = initChain G) (b : edgeAt F (Fin.last _) = edgeAt G (Fin.last _)) :
    F = G := by
  apply edges_ext
  · intro i
    induction i using Fin.lastCases with
    | last => exact congrArg (fun z => z.obj 1) b
    | cast i => exact congrArg (fun z => z.obj i) a
  · intro i
    induction i using Fin.lastCases with
    | last => exact b
    | cast i => exact congrArg (fun z => edgeAt z i) a

abbrev Raw (n : ℕ) := Prism.{v} _⦋n⦌

lemma nd_append (c : Raw.{v} (n+1))
    (h : Prism.δ (Fin.last _) c ∈ Prism.nonDegenerate n)
    (ne : c.2.obj (Fin.last n).castSucc ≠ c.2.obj (Fin.last _)) :
    c ∈ Prism.nonDegenerate (n+1) := by
  by_contra hx
  rw [← SSet.mem_degenerate_iff_notMem_nonDegenerate, SSet.degenerate_eq_iUnion_range_σ,
    Set.mem_iUnion] at hx
  obtain ⟨i,x,rfl⟩ := hx
  induction i using Fin.lastCases with
  | last =>
    apply ne
    change (base.σ (Fin.last n) x.2).obj _ = (base.σ (Fin.last n) x.2).obj (Fin.last n).succ
    exact (nerve.σ_obj _ x.2 _).trans ((congrArg x.2.obj ((Fin.predAbove_castSucc_self _).trans (Fin.predAbove_succ_self _).symm)).trans (nerve.σ_obj _ x.2 _).symm)
  | cast i =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      rw [← Fin.succ_last, ← ConcreteCategory.comp_apply,
        Prism.δ_comp_σ_of_gt (Fin.castSucc_lt_last i), ConcreteCategory.comp_apply] at h
      exact ((Prism.mem_nonDegenerate_iff_notMem_degenerate _).mp h)
        (Prism.σ_mem_degenerate _ _)

lemma lastTime (b : Cell.{v} n) (hb : Mixed b) : b.val.1 (Fin.last _) = 2 := by
  have h : (2 : Fin 3) ∈ Set.range b.val.1 := by
    by_contra e
    exact hb ((mem_horn_iff_notMem_range _ _).mpr ⟨2,by decide,e⟩)
  obtain ⟨i,hi⟩ := h
  exact le_antisymm (Fin.le_last _) (hi ▸ b.val.1.down.toOrderHom.monotone (Fin.le_last i) :
    (2 : Fin 3) ≤ b.val.1 (Fin.last _))

def finalEdge (c : Raw.{v} (n+1)) :=
  base.map (stdSimplex.objEquiv
    (stdSimplex.edge.{v+1} (n+1) (Fin.last n).castSucc (Fin.last _) (Fin.le_last _))).op c.2

lemma final_eq (c : Raw.{v} (n+1)) : finalEdge c = edgeAt c.2 (Fin.last _) := by
  apply ComposableArrows.ext₁ (F := finalEdge c) (G := edgeAt c.2 (Fin.last _)) rfl rfl
  let f := (edgeAt c.2 (Fin.last _)).hom
  exact ((Category.id_comp (f ≫ 𝟙 _)).trans (Category.comp_id f)).symm

def outEdge (b : Cell.{v} n) (o : Fin (b.val.2.obj (Fin.last _)).size) :=
  (nerve.edgeMk (x := b.val.2.obj (Fin.last _)) (y := ⟨1⟩) (inert.{v+1} _ o)).edge

def Appended (b : Cell.{v} n) (o : Fin (b.val.2.obj (Fin.last _)).size)
    (c : Cell.{v} (n+1)) : Prop :=
  Prism.δ (Fin.last _) c.val = b.val ∧ c.val.1 (Fin.last _) = 2 ∧ finalEdge c.val = outEdge b o

lemma exists_append (b : Cell.{v} n) (hb : Mixed b)
    (ne : (b.val.2.obj (Fin.last _)).size ≠ 1) (o : Fin (b.val.2.obj (Fin.last _)).size) :
    ∃ c, Appended b o c := by
  obtain ⟨G,hG,eG⟩ := extend b.val.2 (Y := (⟨1⟩ : PointedArity.{v+1})) (inert _ o)
  let c : Raw.{v} (n+1) := ( (Δ[2] : SSet.{v+1}).σ (Fin.last _) b.val.1, G )
  have face : Prism.δ (Fin.last _) c = b.val := by
    apply Prod.ext
    · change (Δ[2] : SSet.{v+1}).δ (Fin.last (n+1))
        ((Δ[2] : SSet.{v+1}).σ (Fin.last n) b.val.1) = _
      rw [← Fin.succ_last, ← ConcreteCategory.comp_apply, SimplicialObject.δ_comp_σ_succ]
      rfl
    · exact (init_eq G).trans hG
  have diff : c.2.obj (Fin.last n).castSucc ≠ c.2.obj (Fin.last _) := by
    intro e
    have a : G.obj (Fin.last n).castSucc = b.val.2.obj (Fin.last _) :=
      congrArg (fun z => z.obj (Fin.last _)) hG
    have y : G.obj (Fin.last (n+1)) = ⟨1⟩ := congrArg (fun z => z.obj 1) eG
    exact ne (congrArg PointedArity.size (a.symm.trans (e.trans y)))
  refine ⟨⟨c,nd_append c (face.symm ▸ b.property) diff⟩,face,?_,(final_eq c).trans eG⟩
  change b.val.1 ((Fin.last n).predAbove (Fin.last n).succ) = 2
  rw [Fin.predAbove_succ_self]
  exact lastTime b hb

lemma append_unique {b : Cell.{v} n} {o} {c d} (h : Appended b o c) (k : Appended b o d) :
    c = d := by
  have e := h.1.trans k.1.symm
  apply Subtype.ext
  apply Prod.ext
  · apply ULift.ext
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    induction i using Fin.lastCases with
    | last => exact h.2.1.trans k.2.1.symm
    | cast i =>
      have w := congrArg (fun z => z.1 i) e
      change c.val.1 ((Fin.last (n+1)).succAbove i) =
        d.val.1 ((Fin.last (n+1)).succAbove i) at w
      rw [Fin.succAbove_last] at w
      exact w
  · apply extend_unique
    · exact (init_eq c.val.2).symm.trans ((congrArg (fun z => z.2) e).trans (init_eq d.val.2))
    · exact (final_eq c.val).symm.trans ((h.2.2.trans k.2.2.symm).trans (final_eq d.val))

/-- Supply the entire fan from a local description of the matches.
This includes arity zero, where no terminal match is possible. -/
lemma outputs (D : Data.{v}) (b : Cell.{v} n) (hb : Mixed b)
    (ne : (b.val.2.obj (Fin.last _)).size ≠ 1)
    (links : ∀ c i, D.link b c i ↔ i = Fin.last _ ∧ ∃ o, Appended b o c) :
    Nonempty (D.Outputs b) := by
  choose cell w using exists_append b hb ne
  refine ⟨⟨cell,fun o => (links _ _).mpr ⟨rfl,o,w o⟩,?_,fun o => (w o).2.1,
    fun o => (w o).2.2⟩⟩
  intro c i h
  obtain ⟨e,o,t⟩ := (links c i).mp h
  exact ⟨o,append_unique t (w o),e⟩
end TerminalStep

namespace Cost
open TerminalStep Ordered
variable {n : ℕ}

def arrow (c : Raw.{v} n) (i : Fin n) :
    Fin (c.2.obj i.castSucc).size → Option (Fin (c.2.obj i.succ).size) :=
  c.2.map (homOfLE i.castSucc_le_succ)

def cost (c : Raw.{v} n) := ∑ i, weight (arrow c i)

lemma bounded (c : Raw.{v} n) : cost c ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun i _ => by unfold weight; split <;> omega
    _ = _ := by simp

structure Step where
  t : Fin 3
  u : Fin 3
  a : ℕ
  b : ℕ
  f : Fin a → Option (Fin b)

def Step.w (s : Step) := weight s.f
def Step.active (s : Step) := Total s.f
def Step.drop (s : Step) := s.t = s.u ∧ Projection s.f
def Step.vertical (s : Step) := s.t = 0 ∧ s.u = 1 ∧ Projection s.f ∧ Total s.f

def seg (c : Raw.{v} n) (i j : Fin (n+1)) (h : i ≤ j) : Step :=
  ⟨c.1 i,c.1 j,(c.2.obj i).size,(c.2.obj j).size,c.2.map (homOfLE h)⟩

def step (c : Raw.{v} n) (i : Fin n) := seg c i.castSucc i.succ i.castSucc_le_succ

variable (c : Raw.{v} (n+1))
lemma step_face (j : Fin (n+2)) (i : Fin n) :
    step (Prism.δ j c) i = seg c (j.succAbove i.castSucc) (j.succAbove i.succ)
      ((Fin.strictMono_succAbove j).monotone i.castSucc_le_succ) := rfl

lemma before (j : Fin (n+2)) (i : Fin n) (h : i.succ.castSucc < j) :
    step (Prism.δ j c) i = step c i.castSucc := by
  rw [step_face]
  simp only [Fin.succAbove_of_castSucc_lt _ _ h,
    Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr
      (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) h)]
  rfl

lemma after (j : Fin (n+2)) (i : Fin n) (h : j ≤ i.castSucc.castSucc) :
    step (Prism.δ j c) i = step c i.succ := by
  rw [step_face]
  simp only [Fin.succAbove_of_le_castSucc _ _ h,
    Fin.succAbove_of_le_castSucc _ _ (h.trans (Fin.castSucc_le_castSucc_iff.mpr
      i.castSucc_le_succ))]
  rfl

lemma across (i : Fin n) :
    step (Prism.δ i.succ.castSucc c) i =
      seg c i.castSucc.castSucc i.succ.succ (by change i.val ≤ i.val + 1 + 1; omega) := by
  rw [step_face]
  simp only [Fin.succAbove_of_castSucc_lt _ _
    (Fin.castSucc_lt_castSucc_iff.mpr (show i.castSucc < i.succ from Fin.castSucc_lt_succ)),
    Fin.succAbove_of_le_castSucc _ _ le_rfl]

lemma last_cost :
    cost (Prism.δ (Fin.last _) c) + (step c (Fin.last _)).w = cost c := by
  change (∑ i, (step (Prism.δ (Fin.last _) c) i).w) + _ = ∑ i, (step c i).w
  rw [Fin.sum_univ_castSucc (fun i => (step c i).w)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg Step.w (before c _ _ (Fin.castSucc_lt_last _))

lemma first_cost :
    (step c 0).w + cost (Prism.δ 0 c) = cost c := by
  change _ + (∑ i, (step (Prism.δ 0 c) i).w) = ∑ i, (step c i).w
  rw [Fin.sum_univ_succ (fun i => (step c i).w)]
  congr 1

lemma inner_cost (i : Fin n) :
    cost (Prism.δ i.succ.castSucc c) + (step c i.castSucc).w + (step c i.succ).w =
    cost c + (step (Prism.δ i.succ.castSucc c) i).w := by
  let f := fun k => (step c k).w
  let g := fun k => (step (Prism.δ i.succ.castSucc c) k).w
  have e (k : Fin n) (ne : k ≠ i) : g k = f (i.castSucc.succAbove k) := by
    dsimp only [g,f]
    rcases ne.lt_or_gt with h|h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h),
        before c _ _ (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr h))]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h.le),
        after c _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_castSucc_iff.mpr h))]
  have sum : ∑ k, (g k + if k = i then f i.succ else 0) =
      ∑ k, (f (i.castSucc.succAbove k) + if k = i then g i else 0) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k = i
    · subst k
      simp [Fin.succAbove_castSucc_self,add_comm]
    · simp [h,e k h]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at sum
  change (∑ k, g k) + f i.castSucc + f i.succ = (∑ k, f k) + g i
  rw [Fin.sum_univ_succAbove f i.castSucc]
  omega

lemma inner_le (i : Fin n) :
    cost (Prism.δ i.succ.castSucc c) ≤ cost c := by
  have h := inner_cost c i
  have e : (step (Prism.δ i.succ.castSucc c) i).w ≤
      (step c i.castSucc).w + (step c i.succ).w := by
    rw [across]
    have eq : c.2.map (homOfLE (show i.castSucc.castSucc ≤ i.succ.succ by
        change i.val ≤ i.val + 1 + 1; omega)) =
        c.2.map (homOfLE i.castSucc.castSucc_le_succ) ≫
        c.2.map (homOfLE i.succ.castSucc_le_succ) := by
      exact c.2.map_comp (homOfLE i.castSucc.castSucc_le_succ) (homOfLE i.succ.castSucc_le_succ)
    unfold Step.w seg
    dsimp only
    rw [eq]
    exact weight_comp (arrow c i.castSucc) (arrow c i.succ)
  omega

lemma face_le (j : Fin (n+2)) : cost (Prism.δ j c) ≤ cost c := by
  induction j using Fin.lastCases with
  | last => exact (Nat.le_add_right _ _).trans (last_cost c).le
  | cast j =>
    induction j using Fin.cases with
    | zero => exact (Nat.le_add_left _ _).trans (first_cost c).le
    | succ i => exact inner_le c i

lemma factor_cost (i : Fin n) (hp : Projection (arrow c i.castSucc))
    (ht : Total (arrow c i.succ)) : cost (Prism.δ i.succ.castSucc c) = cost c := by
  have h := inner_cost c i
  have e : (step (Prism.δ i.succ.castSucc c) i).w = (step c i.succ).w := by
    rw [across]
    have eq := c.2.map_comp (homOfLE i.castSucc.castSucc_le_succ)
      (homOfLE i.succ.castSucc_le_succ)
    unfold Step.w seg
    dsimp only
    refine Eq.trans ?_ (weight_factor hp ht)
    exact congrArg (fun f : Fin (c.2.obj i.castSucc.castSucc).size →
      Option (Fin (c.2.obj i.succ.succ).size) => weight f) eq
  have z : (step c i.castSucc).w = 0 := ite_eq_left hp
  omega

lemma zero_cost (hp : Projection (arrow c 0)) : cost (Prism.δ 0 c) = cost c := by
  have z : (step c 0).w = 0 := ite_eq_left hp
  have := first_cost c
  omega

lemma end_cost (hp : Projection (arrow c (Fin.last _))) :
    cost (Prism.δ (Fin.last _) c) = cost c := by
  have z : (step c (Fin.last _)).w = 0 := ite_eq_left hp
  have := last_cost c
  omega

lemma eq_of_steps {x y : Raw.{v} (n+1)} (e : ∀ i, step x i = step y i) : x = y := by
  have vtx (i : Fin (n+2)) : x.1 i = y.1 i ∧ (x.2.obj i).size = (y.2.obj i).size := by
    induction i using Fin.lastCases with
    | last => exact ⟨congrArg Step.u (e (Fin.last _)), congrArg Step.b (e (Fin.last _))⟩
    | cast i => exact ⟨congrArg Step.t (e i),congrArg Step.a (e i)⟩
  apply Prod.ext
  · apply ULift.ext
    apply SimplexCategory.Hom.ext
    exact DFunLike.ext _ _ fun i => (vtx i).1
  apply edges_ext
  · exact fun i => congrArg (fun a => (⟨a⟩ : PointedArity.{v+1})) (vtx i).2
  · exact fun i => congrArg (fun s : Step => ComposableArrows.mk₁ (X₀ := (⟨s.a⟩ : PointedArity.{v+1}))
      (X₁ := ⟨s.b⟩) s.f) (e i)

def Step.id (t : Fin 3) (a : ℕ) : Step := ⟨t,t,a,a,some⟩

lemma Step.trivial {s : Step} (hd : s.drop) (ha : s.active) : s = Step.id s.t s.a := by
  obtain ⟨t,u,a,b,f⟩ := s
  obtain ⟨e,p⟩ := hd
  change t = u at e
  obtain ⟨h,q⟩ := p.total ha
  change a = b at h
  subst b u
  have w : f = some := eq_of_heq q
  subst f
  rfl

lemma refl_seg {m} (x : Raw.{v} m) (i : Fin (m+1)) :
    seg x i i le_rfl = Step.id (x.1 i) (x.2.obj i).size := by
  have e : x.2.map (homOfLE (le_refl i)) = 𝟙 (x.2.obj i) := x.2.map_id i
  unfold seg
  rw [e]
  rfl

lemma step_sigma {m} (x : Raw.{v} m) (j i : Fin (m+1)) :
    step (Prism.σ j x) i = seg x (j.predAbove i.castSucc) (j.predAbove i.succ)
      (((SimplexCategory.σ j).toOrderHom.monotone) i.castSucc_le_succ) := rfl

lemma nd_of_steps (h : ∀ i, (step c i).drop → ¬(step c i).active) :
    c ∈ Prism.nonDegenerate (n+1) := by
  by_contra hx
  rw [← SSet.mem_degenerate_iff_notMem_nonDegenerate,SSet.degenerate_eq_iUnion_range_σ,
    Set.mem_iUnion] at hx
  obtain ⟨i,x,rfl⟩ := hx
  specialize h i
  rw [step_sigma] at h
  simp only [Fin.predAbove_castSucc_self,Fin.predAbove_succ_self,refl_seg] at h
  exact h ⟨rfl,Projection.identity⟩ (fun j => ⟨j,rfl⟩)

lemma seg_comp {m} (x : Raw.{v} m) {i j k : Fin (m+1)} (a : i ≤ j) (b : j ≤ k) :
    seg x i k (a.trans b) =
    ⟨x.1 i,x.1 k,(x.2.obj i).size,(x.2.obj k).size,
      fun p => (x.2.map (homOfLE a) p).bind (x.2.map (homOfLE b))⟩ := by
  exact congrArg (fun f : Fin (x.2.obj i).size → Option (Fin (x.2.obj k).size) =>
    Step.mk (x.1 i) (x.1 k) _ _ f) (x.2.map_comp (homOfLE a) (homOfLE b))

lemma seg_skip {m} (x : Raw.{v} m) {i j k : Fin (m+1)} (a : i ≤ j) (b : j ≤ k)
    (hd : (seg x i j a).drop) (ht : (seg x i j a).active) :
    seg x i k (a.trans b) = seg x j k b := by
  rw [seg_comp x a b]
  have aux {s t u : Fin 3} {p q r : ℕ} (f : Fin p → Option (Fin q)) (g : Fin q → Option (Fin r))
      (h : s = t) (hp : Projection f) (ha : Total f) :
      Step.mk s u p r (fun z => (f z).bind g) = Step.mk t u q r g := by
    obtain ⟨e,w⟩ := hp.total ha
    subst q t
    have H : f = some := eq_of_heq w
    subst f
    rfl
  exact aux _ _ hd.1 hd.2 ht

lemma seg_face (j : Fin (n+2)) (p q : Fin (n+1)) (h : p ≤ q) :
    seg (Prism.δ j c) p q h = seg c (j.succAbove p) (j.succAbove q)
      ((Fin.strictMono_succAbove j).monotone h) := rfl

lemma steps_of_nd (h : c ∈ Prism.nonDegenerate (n+1)) (i : Fin (n+1))
    (hd : (step c i).drop) (ht : (step c i).active) : False := by
  apply (Prism.mem_nonDegenerate_iff_notMem_degenerate _).mp h
  rw [SSet.degenerate_eq_iUnion_range_σ,Set.mem_iUnion]
  refine ⟨i,Prism.δ i.succ c,eq_of_steps ?_⟩
  intro j
  refine (step_sigma _ i j).trans ((seg_face c i.succ (i.predAbove j.castSucc) (i.predAbove j.succ) _).trans ?_)
  by_cases e : j = i
  · subst j
    simp only [Fin.predAbove_succ_self,Fin.predAbove_castSucc_self,
      Fin.succAbove_succ_self,refl_seg]
    exact (Step.trivial hd ht).symm
  have ne : j.succ ≠ i.succ := fun t => e (Fin.succ_injective _ t)
  by_cases u : j.castSucc = i.succ
  · have le : i.succ ≤ j.succ := u ▸ j.castSucc_le_succ
    have t := seg_skip c i.castSucc_le_succ le hd ht
    simp only [u,Fin.predAbove_succ_self,Fin.succAbove_succ_self,
      Fin.succ_succAbove_predAbove ne,step]
    exact t
  simp only [Fin.succ_succAbove_predAbove u,Fin.succ_succAbove_predAbove ne]
  rfl
end Cost
namespace Insertion
open Cost TerminalStep
variable {n : ℕ}

def Joins (s p q : Step) : Prop :=
  ∃ (t u r : Fin 3) (a b d : ℕ) (f : Fin a → Option (Fin b)) (g : Fin b → Option (Fin d)),
    t ≤ u ∧ u ≤ r ∧ p = ⟨t,u,a,b,f⟩ ∧ q = ⟨u,r,b,d,g⟩ ∧
    s = ⟨t,r,a,d,fun z => (f z).bind g⟩

lemma joins_face (c : Raw.{v} (n+1)) (i : Fin n) :
    Joins (step (Prism.δ i.succ.castSucc c) i) (step c i.castSucc) (step c i.succ) := by
  rw [across]
  exact ⟨_,_,_,_,_,_,_,_,c.1.down.toOrderHom.monotone i.castSucc.castSucc_le_succ,
    c.1.down.toOrderHom.monotone i.succ.castSucc_le_succ,rfl,rfl,
    seg_comp c i.castSucc.castSucc_le_succ i.succ.castSucc_le_succ⟩

lemma Joins.unique {s p q s'} (h : Joins s p q) (k : Joins s' p q) : s = s' := by
  rcases h with ⟨t,u,r,a,b,d,f,g,_,_,rfl,rfl,rfl⟩
  rcases k with ⟨t',u',r',a',b',d',f',g',_,_,e,w,rfl⟩
  cases e
  cases w
  rfl

lemma around {i : Fin n} (j : Fin (n+1)) :
    (∃ k : Fin n, k < i ∧ j = k.castSucc) ∨ j = i.castSucc ∨ j = i.succ ∨
    (∃ k : Fin n, i < k ∧ j = k.succ) := by
  rcases lt_trichotomy j i.castSucc with lt|eq|gt
  · exact Or.inl ⟨⟨j.val,lt_trans lt i.isLt⟩,lt,rfl⟩
  · exact Or.inr (Or.inl eq)
  obtain ⟨k,rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt gt)
  rcases (Fin.castSucc_lt_succ_iff.mp gt).eq_or_lt with rfl|lt
  · exact .inr (.inr (.inl rfl))
  exact .inr (.inr (.inr ⟨k,lt,rfl⟩))

def Fits (x y : Fin 3 × ℕ) (s : Step) := (s.t,s.a) = x ∧ (s.u,s.b) = y ∧ s.t ≤ s.u

lemma realize (z : Fin (n+1) → Fin 3 × ℕ) (P : Fin n → Step → Prop)
    (h : ∀ j, ∃ s, Fits (z j.castSucc) (z j.succ) s ∧ P j s) :
    ∃ c : Raw.{v} n, ∀ j, P j (step c j) := by
  have aux (x y : Fin 3 × ℕ) (j : Fin n) (s : Step) (a : Fits x y s) (b : P j s) :
      x.1 ≤ y.1 ∧ ∃ f : Fin x.2 → Option (Fin y.2), P j ⟨x.1,y.1,x.2,y.2,f⟩ := by
    rcases a with ⟨rfl,rfl,e⟩
    exact ⟨e,s.f,b⟩
  have a (j : Fin n) := (h j).elim fun s hs => aux _ _ j s hs.1 hs.2
  let t : Fin (n+1) →o Fin 3 := ⟨fun i => (z i).1,
    Fin.monotone_iff_le_succ.mpr (fun i => (a i).1)⟩
  let A := fun i => (⟨(z i).2⟩ : PointedArity.{v+1})
  let f : ∀ i : Fin n, A i.castSucc ⟶ A i.succ := fun i => (a i).2.choose
  refine ⟨(stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk t),
    ComposableArrows.mkOfObjOfMapSucc A f),fun i => ?_⟩
  exact (congrArg (fun g : Fin (z i.castSucc).2 → Option (Fin (z i.succ).2) =>
    P i ⟨(z i.castSucc).1,(z i.succ).1,_,_,g⟩)
    (ComposableArrows.mkOfObjOfMapSucc_map_succ A f i.val i.isLt)).mpr (a i).2.choose_spec

lemma insert (b : Raw.{v} n) (i : Fin n) (p q : Step) (h : Joins (step b i) p q) :
    ∃ c : Raw.{v} (n+1), Prism.δ i.succ.castSucc c = b ∧
      step c i.castSucc = p ∧ step c i.succ = q := by
  let x := fun j : Fin (n+1) => (b.1 j,(b.2.obj j).size)
  let z : Fin (n+2) → Fin 3 × ℕ :=
    Fin.insertNth (α := fun _ => Fin 3 × ℕ) i.succ.castSucc (p.u,p.b) x
  have lt (j : Fin (n+1)) (hj : j < i.succ) : z j.castSucc = x j := by
    have e : z (i.succ.castSucc.succAbove j) = x j := Fin.insertNth_apply_succAbove _ _ _ _
    rwa [Fin.succAbove_castSucc_of_lt _ _ hj] at e
  have ge (j : Fin (n+1)) (hj : i.succ ≤ j) : z j.succ = x j := by
    have e : z (i.succ.castSucc.succAbove j) = x j := Fin.insertNth_apply_succAbove _ _ _ _
    rwa [Fin.succAbove_castSucc_of_le _ _ hj] at e
  have mid : z i.succ.castSucc = (p.u,p.b) := Fin.insertNth_apply_same _ _ _
  let P := fun (j : Fin (n+1)) (s : Step) =>
    (∀ k : Fin n, k < i → j = k.castSucc → s = step b k) ∧
    (j = i.castSucc → s = p) ∧ (j = i.succ → s = q) ∧
    (∀ k : Fin n, i < k → j = k.succ → s = step b k)
  have fit (k : Fin n) : Fits (x k.castSucc) (x k.succ) (step b k) :=
    ⟨rfl,rfl,b.1.down.toOrderHom.monotone k.castSucc_le_succ⟩
  have both : Fits (x i.castSucc) (p.u,p.b) p ∧ Fits (p.u,p.b) (x i.succ) q := by
    have w := fit i
    rcases h with ⟨t,u,r,a,d,l,f,g,tu,ur,rfl,rfl,e⟩
    rw [e] at w
    exact ⟨⟨w.1,rfl,tu⟩,rfl,w.2.1,ur⟩
  have ex (j : Fin (n+1)) : ∃ s, Fits (z j.castSucc) (z j.succ) s ∧ P j s := by
    rcases around (i := i) j with ⟨k,hk,rfl⟩|rfl|rfl|⟨k,hk,rfl⟩
    · rw [Fin.succ_castSucc,lt _ (Fin.castSucc_lt_succ_iff.mpr hk.le),
        lt _ (Fin.succ_lt_succ_iff.mpr hk)]
      exact ⟨_,fit k,by simp [P]; grind [Fin.ext_iff, Fin.lt_def]⟩
    · rw [Fin.succ_castSucc,mid,lt _ Fin.castSucc_lt_succ]
      exact ⟨_,both.1,by simp [P]; grind [Fin.ext_iff, Fin.lt_def]⟩
    · rw [mid,ge _ le_rfl]
      exact ⟨_,both.2,by simp [P]; grind [Fin.ext_iff, Fin.lt_def]⟩
    · rw [← Fin.succ_castSucc,ge _ (Fin.succ_le_castSucc_iff.mpr hk),
        ge _ (Fin.succ_le_succ_iff.mpr hk.le)]
      exact ⟨_,fit k,by simp [P]; grind [Fin.ext_iff, Fin.lt_def]⟩
  obtain ⟨c,w⟩ := realize.{v} z P ex
  have wp := (w _).2.1 (rfl : i.castSucc = _)
  have wq := (w _).2.2.1 (rfl : i.succ = _)
  refine ⟨c,?_,wp,wq⟩
  suffices ∀ j, step (Prism.δ i.succ.castSucc c) j = step b j by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => exact eq_of_steps this
  intro k
  rcases lt_trichotomy k i with hk|rfl|hk
  · rw [before c _ k (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hk))]
    exact (w _).1 _ hk rfl
  · have a := joins_face c k
    rw [wp,wq] at a
    exact a.unique h
  · rw [after c _ k (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_castSucc_iff.mpr hk))]
    exact (w _).2.2.2 _ hk rfl

lemma around_eq (i : Fin n) {c d : Raw.{v} (n+1)}
    (h : Prism.δ i.succ.castSucc c = Prism.δ i.succ.castSucc d)
    (p : step c i.castSucc = step d i.castSucc) (q : step c i.succ = step d i.succ) :
    c = d := by
  apply eq_of_steps
  intro j
  rcases around (i := i) j with ⟨k,hk,rfl⟩|rfl|rfl|⟨k,hk,rfl⟩
  · have w := Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hk)
    rw [← before c _ k w,← before d _ k w,h]
  · exact p
  · exact q
  · have w := Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_castSucc_iff.mpr hk)
    rw [← after c _ k w,← after d _ k w,h]

def Proper (s : Step) := s.drop → ¬s.active

lemma around_nd (i : Fin n) (c : Raw.{v} (n+1)) (h : Prism.δ i.succ.castSucc c ∈ Prism.nonDegenerate n)
    (p : Proper (step c i.castSucc)) (q : Proper (step c i.succ)) :
    c ∈ Prism.nonDegenerate (n+1) := by
  apply nd_of_steps
  intro j
  have t (k : Fin n) : Proper (step (Prism.δ i.succ.castSucc c) k) := by
    cases n with
    | zero => exact Fin.elim0 k
    | succ n => exact steps_of_nd _ h k
  rcases around (i := i) j with ⟨k,hk,rfl⟩|rfl|rfl|⟨k,hk,rfl⟩
  · rw [← before c _ k (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hk))]
    exact t k
  · exact p
  · exact q
  · rw [← after c _ k (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_castSucc_iff.mpr hk))]
    exact t k

open Ordered

lemma Joins.active {s p q} (h : Joins s p q) (hp : p.active) (hq : q.active) : s.active := by
  rcases h with ⟨t,u,r,a,b,d,f,g,_,_,rfl,rfl,rfl⟩
  intro i
  obtain ⟨j,e⟩ := hp i
  obtain ⟨k,w⟩ := hq j
  change f i = some j at e
  exact ⟨k,show (f i).bind g = some k by rw [e]; exact w⟩

lemma Joins.left {s p q} (h : Joins s p q) (hs : s.active) : p.active := by
  rcases h with ⟨t,u,r,a,b,d,f,g,_,_,rfl,rfl,rfl⟩
  intro i
  obtain ⟨j,e⟩ := hs i
  change (f i).bind g = some j at e
  cases a : f i with
  | none => simp [a] at e
  | some j => exact ⟨j,a⟩

lemma Joins.after_drop {s p q} (h : Joins s p q) (hp : p.drop) (ha : q.active)
    (hn : Proper q) : ¬s.drop := by
  rcases h with ⟨t,u,r,a,b,d,f,g,_,_,rfl,rfl,rfl⟩
  rintro ⟨e,hg⟩
  have tu : t = u := hp.1
  have tr : t = r := e
  have w : weight g = 0 := (weight_factor hp.2 ha).symm.trans (ite_eq_left hg)
  have pg : Projection g := by
    by_contra h
    simp [weight,h] at w
  exact hn ⟨tu.symm.trans tr,pg⟩ ha

lemma Joins.before_vertical {s p q} (h : Joins s p q) (hq : q.vertical) (hn : Proper p) :
    ¬s.vertical := by
  rcases h with ⟨t,u,r,a,b,d,f,g,_,_,rfl,rfl,rfl⟩
  rintro ⟨e,_,proj,act⟩
  have tu : t = u := e.trans hq.1.symm
  obtain ⟨bd,w⟩ := Projection.total hq.2.2.1 hq.2.2.2
  change b = d at bd
  subst d
  have ge : g = some := eq_of_heq w
  subst g
  change Projection (fun i => (f i).bind some) at proj
  change Total (fun i => (f i).bind some) at act
  have e : (fun i => (f i).bind some) = f := by funext i; cases f i <;> rfl
  rw [e] at proj act
  exact hn ⟨tu,proj⟩ act

lemma drop_split (s : Step) (mono : s.t ≤ s.u) (bad : ¬s.active) (nd : ¬s.drop) :
    ∃ p q, Joins s p q ∧ p.drop ∧ ¬p.active ∧ q.active ∧ Proper q := by
  obtain ⟨t,u,a,b,f⟩ := s
  obtain ⟨g,hg,e⟩ := factor f
  let p : Step := ⟨t,t,a,_,erase (support f)⟩
  let q : Step := ⟨t,u,_,b,g⟩
  have h : Joins ⟨t,u,a,b,f⟩ p q :=
    ⟨t,t,u,a,_,b,_,g,le_rfl,mono,rfl,rfl,congrArg (Step.mk t u a b) e⟩
  have hp : p.drop := ⟨rfl,erase_projection _⟩
  refine ⟨p,q,h,hp,fun z => bad (h.active z hg),hg,fun d _ => nd ?_⟩
  exact ⟨d.1,e.symm ▸ (erase_projection _).comp d.2⟩

lemma vertical_split (s : Step) (t : s.t = 0) (u : s.u = 1)
    (a : s.active) (nd : ¬s.vertical) :
    ∃ p q, Joins s p q ∧ p.active ∧ Proper p ∧ q.vertical := by
  obtain ⟨x,y,k,l,f⟩ := s
  change x = 0 at t
  change y = 1 at u
  subst x y
  exact ⟨⟨0,0,k,l,f⟩,⟨0,1,l,l,some⟩,⟨0,0,1,k,l,l,f,some,le_rfl,by decide,rfl,rfl,
    congrArg (Step.mk _ _ _ _) (by funext i; cases f i <;> rfl)⟩,a,
    fun h _ => nd ⟨rfl,rfl,h.2,a⟩,rfl,rfl,Projection.identity,fun j => ⟨j,rfl⟩⟩

lemma Joins.drop_unique {s p q p' q'} (h : Joins s p q) (k : Joins s p' q')
    (hp : p.drop) (ha : q.active) (hp' : p'.drop) (ha' : q'.active) : p = p' ∧ q = q' := by
  rcases h with ⟨t,u,r,a,b,d,f,g,_,_,rfl,rfl,rfl⟩
  rcases k with ⟨t',u',r',a',b',d',f',g',_,_,rfl,rfl,e⟩
  injection e with et er ea ed eq
  subst t' r' a' d'
  have eq := eq_of_heq eq
  have tu : t = u := hp.1
  have tu' : t = u' := hp'.1
  subst u u'
  have supp : support f = support f' := by
    rw [← support_factor (f := f) (g := g) ha,eq,support_factor ha']
  have bb : b = b' := hp.2.canonical.choose.symm.trans
    ((congrArg Finset.card supp).trans hp'.2.canonical.choose)
  subst b'
  have ff : f = f' := hp.2.same hp'.2 supp
  subst f'
  have gg : g = g' := by
    obtain ⟨w,H⟩ := hp.2
    funext i
    have e := congrFun eq (w i)
    change (f (w i)).bind g = (f (w i)).bind g' at e
    have z : f (w i) = some i := (H _ _).mpr rfl
    rw [z] at e
    exact e
  subst g'
  exact ⟨rfl,rfl⟩

lemma Joins.vertical_unique {s p q p' q'} (h : Joins s p q) (k : Joins s p' q')
    (hq : q.vertical) (hq' : q'.vertical) : p = p' ∧ q = q' := by
  rcases h with ⟨t,u,r,a,b,d,f,g,_,_,rfl,rfl,rfl⟩
  rcases k with ⟨t',u',r',a',b',d',f',g',_,_,rfl,rfl,e⟩
  injection e with et er ea ed eq
  subst t' r' a' d'
  have eq := eq_of_heq eq
  have uu : u = u' := hq.1.trans hq'.1.symm
  subst u'
  obtain ⟨bd,w⟩ := Projection.total hq.2.2.1 hq.2.2.2
  obtain ⟨bd',w'⟩ := Projection.total hq'.2.2.1 hq'.2.2.2
  change b = d at bd
  change b' = d at bd'
  subst b b'
  have ge : g = some := eq_of_heq w
  have ge' : g' = some := eq_of_heq w'
  subst g g'
  have ff : f = f' := by simpa using eq
  subst f'
  exact ⟨rfl,rfl⟩
end Insertion

namespace Blocks
open Cost TerminalStep Insertion Ordered
variable {n : ℕ}

def endSize (x : Raw.{v} n) := (x.2.obj (Fin.last _)).size
def Active (x : Raw.{v} n) := ∀ i, (step x i).active
def Cut (x : Raw.{v} n) (i : Fin n) :=
  ¬ (step x i).active ∧ ∀ k, i < k → (step x k).active
def First (x : Raw.{v} n) (i : Fin (n+1)) :=
  x.1 i = 1 ∧ ∀ k, k < i → x.1 k = 0

lemma First.unique {x : Raw.{v} n} {i j} (a : First x i) (b : First x j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact absurd (a.1.symm.trans (b.2 i h)) (by decide)
  · exact h
  · exact absurd (b.1.symm.trans (a.2 j h)) (by decide)

lemma Cut.unique {x : Raw.{v} n} {i j} (a : Cut x i) (b : Cut x j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (b.1 (a.2 j h)).elim
  · exact h
  · exact (a.1 (b.2 i h)).elim

lemma vertical_first {x : Raw.{v} n} {i} (h : (step x i).vertical) : First x i.succ := by
  refine ⟨h.2.1,fun k hk => ?_⟩
  exact le_antisymm ((x.1.down.toOrderHom.monotone (Fin.le_castSucc_iff.mpr hk)).trans
    (show x.1 i.castSucc = 0 from h.1).le) (Fin.zero_le _)

lemma first_exists {b : Cell.{v} n} (h : Mixed b) : ∃ i, First b.val i := by
  have ex : (1 : Fin 3) ∈ Set.range b.val.1 := by
    by_contra e
    exact h ((mem_horn_iff_notMem_range _ _).mpr ⟨1,by decide,e⟩)
  obtain ⟨i,hi⟩ := ex
  let s := Finset.univ.filter (fun k => b.val.1 k = 1)
  have m : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have e := (Finset.mem_filter.mp (s.min'_mem m)).2
  refine ⟨s.min' m,e,fun k hk => ?_⟩
  have le : b.val.1 k ≤ 1 := (b.val.1.down.toOrderHom.monotone hk.le).trans e.le
  have ne : b.val.1 k ≠ 1 := fun eq => hk.not_ge (s.min'_le k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩))
  revert ne le
  generalize b.val.1 k = w
  decide +revert

lemma cut_exists {x : Raw.{v} n} (h : ¬Active x) : ∃ i, Cut x i := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp h
  let s := Finset.univ.filter fun j => ¬(step x j).active
  have m : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨s.max' m,(Finset.mem_filter.mp (s.max'_mem m)).2,fun k hk => ?_⟩
  by_contra e
  exact hk.not_ge (s.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

/-- For a unary endpoint, remove the target of the last discard if it is
an ordered constant-time projection. If all maps are total, remove the
source of the vertical transition from time zero to time one. -/
def UpperAt (x : Raw.{v} n) (j : Fin (n+1)) : Prop :=
  endSize x = 1 ∧ ((∃ i, Cut x i ∧ (step x i).drop ∧ j = i.succ) ∨
    (Active x ∧ ∃ i, (step x i).vertical ∧ j = i.castSucc))

def low (b : Cell.{v} n) := ∀ i, ¬UpperAt b.val i
def link (b : Cell.{v} n) (c : Cell.{v} (n+1)) (j : Fin (n+2)) :=
  UpperAt c.val j ∧ Mixed b ∧ Prism.δ j c.val = b.val

lemma low_end {b : Cell.{v} n} (ne : endSize b.val ≠ 1) : low b :=
  fun _ h => ne h.1

lemma low_cut {b : Cell.{v} n} {i} (h : Cut b.val i) (ne : ¬(step b.val i).drop) : low b := by
  rintro j ⟨_,⟨k,hk,d,_⟩|⟨a,_⟩⟩
  · exact ne (h.unique hk ▸ d)
  exact h.1 (a i)

lemma low_act {b : Cell.{v} n} (a : Active b.val) (ne : ∀ i, ¬(step b.val i).vertical) :
    low b := by
  rintro j ⟨_,⟨k,hk,_⟩|⟨_,k,v,_⟩⟩
  · exact hk.1 (a k)
  exact ne k v

variable (x : Raw.{v} (n+1))
lemma face_end (j : Fin (n+2)) (h : j ≠ Fin.last _) :
    endSize (Prism.δ j x) = endSize x := by
  change (x.2.obj (j.succAbove (Fin.last n))).size = _
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.mpr
    (lt_of_le_of_ne (Fin.le_last _) h)),Fin.succ_last]
  rfl

lemma face_time (j : Fin (n+2)) (k : Fin (n+1)) :
    (Prism.δ j x).1 k = x.1 (j.succAbove k) := rfl

lemma keep_mixed {c : Cell.{v} (n+1)} {j} {b : Cell.{v} n}
    (e : Prism.δ j c.val = b.val) (hb : Mixed b) : Mixed c := by
  intro h
  obtain ⟨q,nq,w⟩ := (mem_horn_iff_notMem_range _ _).mp h
  apply hb
  refine (mem_horn_iff_notMem_range _ _).mpr ⟨q,nq,?_⟩
  rintro ⟨k,rfl⟩
  exact w ⟨j.succAbove k,congrArg (fun z => z.1 k) e⟩

lemma remove_mixed {c : Cell.{v} (n+1)} (hc : Mixed c) {j}
    (u : UpperAt c.val j) (nd : Prism.δ j c.val ∈ Prism.nonDegenerate n) :
    Mixed (⟨_,nd⟩ : Cell.{v} n) := by
  intro h
  obtain ⟨q,nq,w⟩ := (mem_horn_iff_notMem_range _ _).mp h
  apply hc
  refine (mem_horn_iff_notMem_range _ _).mpr ⟨q,nq,?_⟩
  rintro ⟨k,rfl⟩
  by_cases e : k = j
  · subst k
    rcases u.2 with ⟨i,_,d,rfl⟩|⟨_,i,v,rfl⟩
    · refine w ⟨i,?_⟩
      change c.val.1 (i.succ.succAbove i) = _
      rw [Fin.succAbove_succ_self]
      exact d.1
    exact nq v.1
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq e
  exact w ⟨l,(face_time c.val j l).trans (congrArg (fun a => c.val.1 a) hl)⟩

lemma active_face (a : Active x) (j : Fin (n+2)) : Active (Prism.δ j x) := by
  intro k
  rcases lt_trichotomy j k.succ.castSucc with h|rfl|h
  · rw [after x _ k (Fin.le_castSucc_iff.mpr (show j < k.castSucc.succ by
      rw [Fin.succ_castSucc]; exact h))]
    exact a _
  · exact (joins_face x k).active (a _) (a _)
  rw [before x _ k h]
  exact a _

lemma tail_face (j : Fin (n+2)) (k : Fin n)
    (a : ∀ l, k.castSucc ≤ l → (step x l).active) :
    (step (Prism.δ j x) k).active := by
  rcases lt_trichotomy j k.succ.castSucc with h|rfl|h
  · rw [after x _ k (Fin.le_castSucc_iff.mpr (show j < k.castSucc.succ by
      rw [Fin.succ_castSucc]; exact h))]
    exact a _ k.castSucc_le_succ
  · exact (joins_face x k).active (a _ le_rfl) (a _ k.castSucc_le_succ)
  rw [before x _ k h]
  exact a _ le_rfl

lemma cut_face (i : Fin n) (h : Cut x i.castSucc) :
    Cut (Prism.δ i.succ.castSucc x) i := by
  refine ⟨fun a => h.1 ((joins_face x i).left a),fun k hk => ?_⟩
  exact tail_face x _ k fun l hl => h.2 l
    ((Fin.castSucc_lt_castSucc_iff.mpr hk).trans_le hl)

lemma cut_back (i : Fin n) (h : Cut (Prism.δ i.succ.castSucc x) i)
    (bad : ¬(step x i.castSucc).active) (a : (step x i.succ).active) :
    Cut x i.castSucc := by
  refine ⟨bad,fun k hk => ?_⟩
  obtain ⟨l,rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hk)
  rcases (Fin.castSucc_lt_succ_iff.mp hk).eq_or_lt with rfl|lt
  · exact a
  rw [← after x _ l (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_castSucc_iff.mpr lt))]
  exact h.2 _ lt

lemma active_back (i : Fin n) (h : Active (Prism.δ i.succ.castSucc x))
    (p : (step x i.castSucc).active) (q : (step x i.succ).active) : Active x := by
  intro j
  rcases around (i := i) j with ⟨k,hk,rfl⟩|rfl|rfl|⟨k,hk,rfl⟩
  · rw [← before x _ k (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hk))]
    exact h _
  · exact p
  · exact q
  rw [← after x _ k (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_castSucc_iff.mpr hk))]
  exact h _

lemma proper_of_nd {m} (c : Cell.{v} m) (i : Fin m) : Proper (step c.val i) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m => exact steps_of_nd c.val c.property i

lemma nd_iff {m} (y : Raw.{v} m) :
    y ∈ Prism.nonDegenerate m ↔ ∀ i, Proper (step y i) := by
  refine ⟨fun h => proper_of_nd ⟨_,h⟩,fun h => ?_⟩
  cases m with
  | zero => simp; trivial
  | succ m => exact nd_of_steps y h

lemma upper_nd (c : Cell.{v} (n+1)) {j} (u : UpperAt c.val j) :
    Prism.δ j c.val ∈ Prism.nonDegenerate n := by
  rw [nd_iff]
  intro k
  rcases lt_trichotomy j k.succ.castSucc with lt|rfl|gt
  · rw [after c.val _ k (Fin.le_castSucc_iff.mpr (show j < k.castSucc.succ by
      rw [Fin.succ_castSucc]; exact lt))]
    exact proper_of_nd c _
  · rcases u.2 with ⟨i,h,_,e⟩|⟨_,i,v,e⟩
    · rw [← Fin.succ_castSucc] at e
      obtain rfl := Fin.succ_injective _ e
      exact fun _ => (cut_face c.val _ h).1
    · obtain rfl := Fin.castSucc_injective _ e
      intro d _
      rw [across] at d
      have t : c.val.1 k.castSucc.castSucc ≤ 0 :=
        (c.val.1.down.toOrderHom.monotone k.castSucc.castSucc_le_succ).trans
          (show c.val.1 k.castSucc.succ = 0 from v.1).le
      have e : c.val.1 k.castSucc.castSucc = 1 := d.1.trans v.2.1
      exact absurd (e ▸ t : (1 : Fin 3) ≤ 0) (by decide)
  rw [before c.val _ k gt]
  exact proper_of_nd c _

lemma first_face (i : Fin (n+1)) (v : (step x i).vertical) :
    First (Prism.δ i.castSucc x) i := by
  constructor
  · rw [face_time,Fin.succAbove_castSucc_self]
    exact v.2.1
  intro k hk
  rw [face_time,Fin.succAbove_castSucc_of_lt _ _ hk]
  exact (vertical_first v).2 _ (Fin.castSucc_lt_succ_iff.mpr hk.le)

lemma end_ne (c : Cell.{v} (n+1)) (u : endSize c.val = 1)
    (d : (step c.val (Fin.last _)).drop) :
    endSize (Prism.δ (Fin.last _) c.val) ≠ 1 := by
  intro e
  change (c.val.2.obj ((Fin.last (n+1)).succAbove (Fin.last n))).size = 1 at e
  rw [Fin.succAbove_last] at e
  have one (s : Step) (a : s.a = 1) (b : s.b = 1) (p : Projection s.f) : s.active := by
    obtain ⟨t,r,k,l,f⟩ := s
    change k = 1 at a
    change l = 1 at b
    subst k l
    obtain ⟨w,H⟩ := p
    exact fun i => ⟨0,(H _ _).mpr (Subsingleton.elim _ _)⟩
  exact proper_of_nd c _ d (one _ e u d.2)

lemma lower_face (c : Cell.{v} (n+1)) {j} (u : UpperAt c.val j) :
    low (⟨_,upper_nd c u⟩ : Cell.{v} n) := by
  rcases u with ⟨a,⟨i,h,d,rfl⟩|⟨t,i,v,rfl⟩⟩
  · induction i using Fin.lastCases with
    | last => exact low_end (end_ne c a d)
    | cast i =>
      exact low_cut (cut_face c.val i h) ((joins_face c.val i).after_drop d
        (h.2 _ Fin.castSucc_lt_succ) (proper_of_nd c _))
  apply low_act (active_face c.val t _)
  intro k vk
  have e := (first_face c.val i v).unique (vertical_first vk)
  subst i
  exact (joins_face c.val k).before_vertical v (proper_of_nd c _) vk

lemma valid {b : Cell.{v} n} {c j} (w : link b c j) :
    Mixed b ∧ low b ∧ Mixed c ∧ ¬low c ∧ Prism.δ j c.val = b.val := by
  obtain ⟨u,h,e⟩ := w
  have eq : (⟨_,upper_nd c u⟩ : Cell.{v} n) = b := Subtype.ext e
  exact ⟨h,eq ▸ lower_face c u,keep_mixed e h,fun l => l j u,e⟩

lemma cover (c : Cell.{v} (n+1)) (h : Mixed c) (l : ¬low c) : ∃ b i, link b c i := by
  obtain ⟨i,u⟩ := not_forall.mp l
  have u := Classical.byContradiction u
  exact ⟨⟨_,upper_nd c u⟩,i,u,remove_mixed h u _,rfl⟩

/- Within a fixed dimension and weight the lowest priorities belong
to active chains, in reverse order of their first time-one vertex.
Next come chains ordered by their last discard, then nonunary endpoints. -/
open Classical in
def priority {m} (b : Cell.{v} m) :=
  if endSize b.val = 1 then
    if h : ∃ i, Cut b.val i then m + 2 + h.choose.val
    else if e : ∃ j, First b.val j then m + 1 - e.choose.val else 0
  else 2*m+3

lemma pr_bound (b : Cell.{v} n) : priority b < 2*n+4 := by
  unfold priority
  split_ifs <;> omega

lemma pr_end {b : Cell.{v} n} (h : endSize b.val ≠ 1) : priority b = 2*n+3 := by
  unfold priority
  rw [ite_eq_right h]

lemma pr_unary {b : Cell.{v} n} (h : endSize b.val = 1) : priority b < 2*n+3 := by
  unfold priority
  rw [ite_eq_left h]
  split_ifs <;> omega

lemma pr_cut {b : Cell.{v} n} (h : endSize b.val = 1) {i} (a : Cut b.val i) :
    priority b = n+2+i.val := by
  have ex := Exists.intro i a
  unfold priority
  rw [ite_eq_left h,dite_eq_left ex,ex.choose_spec.unique a]

lemma pr_first {b : Cell.{v} n} (h : endSize b.val = 1) (a : Active b.val)
    {i} (w : First b.val i) : priority b = n+1-i.val := by
  have ex := Exists.intro i w
  have ne : ¬∃ i, Cut b.val i := by rintro ⟨j,hj⟩; exact hj.1 (a j)
  unfold priority
  rw [ite_eq_left h,dite_eq_right ne,dite_eq_left ex,ex.choose_spec.unique w]

def score (b : Cell.{v} n) := cost b.val * (2*n+4) + priority b
def bound (n : ℕ) := (n+1)*(2*n+4)

lemma score_lt {a b : Cell.{v} n} (h : cost a.val < cost b.val) : score a < score b := by
  have t := Nat.mul_le_mul_right (2*n+4) h
  rw [Nat.succ_mul] at t
  have := pr_bound a
  unfold score
  omega

lemma score_bound (b : Cell.{v} n) : score b < bound n := by
  have t := Nat.mul_le_mul_right (2*n+4) (bounded b.val)
  have := pr_bound b
  unfold score bound
  rw [Nat.succ_mul n (2*n+4)]
  omega

lemma match_cost (j) (u : UpperAt x j) : cost (Prism.δ j x) = cost x := by
  rcases u.2 with ⟨i,h,d,rfl⟩|⟨a,i,v,rfl⟩
  · induction i using Fin.lastCases with
    | last => exact end_cost x d.2
    | cast k => exact factor_cost x k d.2 (h.2 _ Fin.castSucc_lt_succ)
  induction i using Fin.cases with
  | zero => exact zero_cost x v.2.2.1
  | succ k =>
    have e := inner_cost x k
    have t : (step x k.succ).w = 0 := ite_eq_left v.2.2.1
    have s : (step (Prism.δ k.succ.castSucc x) k).w = (step x k.castSucc).w := by
      have aux {s p q} (h : Joins s p q) (w : q.vertical) : s.w = p.w := by
        rcases h with ⟨t,u,r,l,m,d,f,g,_,_,rfl,rfl,rfl⟩
        obtain ⟨md,eq⟩ := Projection.total w.2.2.1 w.2.2.2
        change m = d at md
        subst d
        have ge : g = some := eq_of_heq eq
        subst g
        exact congrArg weight (show (fun i => (f i).bind some) = f by
          funext i; cases f i <;> rfl)
      exact aux (joins_face x k) v
    omega

lemma last_strict {c : Cell.{v} (n+1)} (hc : Mixed c) (a : (step c.val (Fin.last _)).active)
    {b : Cell.{v} n} (hb : Mixed b) (e : Prism.δ (Fin.last _) c.val = b.val) :
    cost b.val < cost c.val := by
  have time : (step c.val (Fin.last _)).t = (step c.val (Fin.last _)).u := by
    have t := congrArg (fun z => z.1 (Fin.last n)) e
    change c.val.1 ((Fin.last _).succAbove (Fin.last n)) = b.val.1 (Fin.last n) at t
    rw [Fin.succAbove_last] at t
    exact (t.trans (lastTime b hb)).trans (lastTime c hc).symm
  have ne : ¬Projection (step c.val (Fin.last _)).f :=
    fun p => proper_of_nd c _ ⟨time,p⟩ a
  have w : (step c.val (Fin.last _)).w = 1 := ite_eq_right ne
  have t := last_cost c.val
  rw [w,e] at t
  omega

/-- After a deletion before or at the source, the step at the old index
is active. A later deletion preserves the mark unless the endpoint is lost.
Hence any remaining discard in a lower face occurs strictly earlier. -/
lemma pr_drop {c : Cell.{v} (n+1)} (a : endSize c.val = 1)
    (i : Fin n) (h : Cut c.val i.castSucc) (d : (step c.val i.castSucc).drop)
    {b : Cell.{v} n} (eb : Prism.δ i.succ.castSucc c.val = b.val)
    {j : Fin (n+2)} (ne : j ≠ i.succ.castSucc) (jl : j ≠ Fin.last _)
    {z : Cell.{v} n} (ez : Prism.δ j c.val = z.val) (l : low z) : priority z < priority b := by
  have bz : endSize z.val = 1 := ez ▸ (face_end c.val j jl).trans a
  have bb : endSize b.val = 1 := eb ▸ (face_end c.val _ (Fin.castSucc_lt_last i.succ).ne).trans a
  have hc : Cut b.val i := eb ▸ cut_face c.val i h
  rw [pr_cut bb hc]
  have tail (k : Fin n) (hk : i < k) : (step z.val k).active := by
    rw [← ez]
    exact tail_face c.val _ k fun r hr => h.2 r
      ((Fin.castSucc_lt_castSucc_iff.mpr hk).trans_le hr)
  have ai : (step z.val i).active := by
    by_contra bad
    apply l i.succ
    refine ⟨bz,.inl ⟨i,⟨bad,tail⟩,?_,rfl⟩⟩
    rcases ne.lt_or_gt with hj|hj
    · apply False.elim
      apply bad
      rw [← ez,after c.val _ i (Fin.le_castSucc_iff.mpr (show j < i.castSucc.succ by
        rw [Fin.succ_castSucc]; exact hj))]
      exact h.2 _ Fin.castSucc_lt_succ
    rw [← ez,before c.val _ _ hj]
    exact d
  have small (k) (hk : Cut z.val k) : k.val < i.val := by
    rcases lt_trichotomy k i with lt|rfl|gt
    · exact lt
    · exact (hk.1 ai).elim
    · exact (hk.1 (tail _ gt)).elim
  unfold priority
  rw [ite_eq_left bz]
  split
  · next w => exact Nat.add_lt_add_left (small _ w.choose_spec) _
  split <;> omega

lemma pr_vertical {c : Cell.{v} (n+1)} (a : endSize c.val = 1)
    (i : Fin (n+1)) (t : Active c.val) (v : (step c.val i).vertical)
    {b : Cell.{v} n} (eb : Prism.δ i.castSucc c.val = b.val)
    {j : Fin (n+2)} (ne : j ≠ i.castSucc) (jl : j ≠ Fin.last _)
    {z : Cell.{v} n} (ez : Prism.δ j c.val = z.val) (l : low z) (hz : Mixed z) :
    priority z < priority b := by
  have bz : endSize z.val = 1 := ez ▸ (face_end c.val j jl).trans a
  have bb : endSize b.val = 1 := eb ▸ (face_end c.val _ (Fin.castSucc_lt_last i).ne).trans a
  have fb : First b.val i := eb ▸ first_face c.val i v
  have az : Active z.val := ez ▸ active_face c.val t _
  have ab : Active b.val := eb ▸ active_face c.val t _
  obtain ⟨k,fk⟩ := first_exists hz
  rw [pr_first bb ab fb,pr_first bz az fk]
  have eq : j = i.succ := by
    by_contra h
    rcases ne.lt_or_gt with lt|gt
    · obtain ⟨r,rfl⟩ := Fin.eq_succ_of_ne_zero
        (show i ≠ 0 by intro e; subst i; exact (Fin.zero_le _).not_gt lt)
      apply l r.castSucc
      refine ⟨bz,.inr ⟨az,r,?_,rfl⟩⟩
      rw [← ez,after c.val _ _ (Fin.le_castSucc_iff.mpr (show j < r.castSucc.succ by
        rw [Fin.succ_castSucc]; exact lt))]
      exact v
    have lt : i.succ < j := lt_of_le_of_ne (show i.succ ≤ j from gt) (Ne.symm h)
    induction i using Fin.lastCases with
    | last => exact (Fin.le_last _).not_gt lt
    | cast r =>
      apply l r.castSucc
      refine ⟨bz,.inr ⟨az,r,?_,rfl⟩⟩
      rw [← ez,before c.val _ r (by rw [← Fin.succ_castSucc]; exact lt)]
      exact v
  have lt : i < k := by
    by_contra! le
    have w := fk.1
    rw [← ez,face_time,eq,Fin.succAbove_succ_of_le _ _ le] at w
    exact absurd (w.symm.trans ((vertical_first v).2 _ (Fin.castSucc_lt_succ_iff.mpr le)))
      (by decide)
  omega

lemma earlier {b : Cell.{v} n} {c i} (w : link b c i) (j) (ne : j ≠ i)
    (z : Cell.{v} n) (ez : Prism.δ j c.val = z.val) (hz : Mixed z) (l : low z) :
    score z < score b := by
  have hc := (valid w).2.2.1
  obtain ⟨u,hb,eb⟩ := w
  have eq := match_cost c.val i u
  rw [eb] at eq
  have le := face_le c.val j
  rw [ez,← eq] at le
  rcases le.lt_or_eq with lt|same
  · exact score_lt lt
  unfold score
  rw [same]
  apply Nat.add_lt_add_left
  have last (a : (step c.val (Fin.last _)).active) : j ≠ Fin.last _ := by
    rintro rfl
    exact (last_strict hc a hz ez).ne (same.trans eq)
  rcases u with ⟨a,⟨r,h,d,rfl⟩|⟨t,r,v,rfl⟩⟩
  · induction r using Fin.lastCases with
    | last =>
      have en : endSize b.val ≠ 1 := eb ▸ end_ne c a d
      rw [pr_end en]
      exact pr_unary (ez ▸ (face_end c.val j ne).trans a)
    | cast r => exact pr_drop a r h d eb ne (last (h.2 _ (Fin.castSucc_lt_last _))) ez l
  exact pr_vertical a r t v eb ne (last (t _)) ez l hz

def data : Data.{v} where
  low := low
  link := link
  score := score
  bound := bound
  bounded := score_bound
  valid := valid
  cover := cover
  earlier := earlier

lemma terminal_link {b : Cell.{v} n} (hb : Mixed b) (e : endSize b.val ≠ 1)
    (c : Cell.{v} (n+1)) (j) :
    link b c j ↔ j = Fin.last _ ∧ ∃ o, Appended b o c := by
  have sz : ∀ (h : Prism.δ (Fin.last _) c.val = b.val),
      (step c.val (Fin.last _)).a = endSize b.val := by
    intro h
    rw [← h]
    change _ = (c.val.2.obj ((Fin.last (n+1)).succAbove (Fin.last n))).size
    rw [Fin.succAbove_last]
    rfl
  let S := step c.val (Fin.last _)
  have edge : finalEdge c.val = ComposableArrows.mk₁ (X₀ := (⟨S.a⟩ : PointedArity.{v+1}))
      (X₁ := ⟨S.b⟩) S.f := final_eq _
  constructor
  · intro w
    have hc := (valid w).2.2.1
    obtain ⟨⟨a,u⟩,_,f⟩ := w
    have jl : j = Fin.last _ := by
      by_contra ne
      exact e (f ▸ (face_end c.val _ ne).trans a)
    subst j
    have proj : Projection S.f := by
      rcases u with ⟨i,_,d,eq⟩|⟨_,i,_,eq⟩
      · have h : Fin.last n = i := Fin.succ_injective _ eq
        subst i
        exact d.2
      · exact ((Fin.castSucc_lt_last i).ne eq.symm).elim
    have aux (s : Step) (m : ℕ) (hm : s.a = m) (h : s.b = 1) (p : Projection s.f) :
        ∃ o : Fin m, ComposableArrows.mk₁ (X₀ := (⟨s.a⟩ : PointedArity.{v+1}))
          (X₁ := ⟨s.b⟩) s.f = (nerve.edgeMk (x := (⟨m⟩ : PointedArity.{v+1}))
            (y := ⟨1⟩) (inert _ o)).edge := by
      obtain ⟨t,r,k,l,g⟩ := s
      change k = m at hm
      change l = 1 at h
      subst l m
      obtain ⟨d,D⟩ := p
      have eq : g = inert.{v+1} k (d 0) := by
        funext i
        by_cases hi : i = d 0
        · subst i
          exact ((D _ _).mpr rfl).trans (by simp [inert])
        cases w : g i with
        | none => simp [inert,hi]
        | some z =>
          have z0 := Subsingleton.elim z 0
          subst z
          exact (hi ((D _ _).mp w).symm).elim
      exact ⟨d 0,congrArg (fun g : Fin k → Option (Fin 1) =>
        ComposableArrows.mk₁ (X₀ := (⟨k⟩ : PointedArity.{v+1})) (X₁ := ⟨1⟩) g) eq⟩
    obtain ⟨o,ho⟩ := aux S _ (sz f) a proj
    exact ⟨rfl,o,f,lastTime c hc,edge.trans ho⟩
  rintro ⟨rfl,o,f,t,y⟩
  have a : endSize c.val = 1 := congrArg (fun z => (z.obj 1).size) y
  have p : Projection S.f := by
    let P := fun z : ComposableArrows PointedArity.{v+1} 1 =>
      Projection (n := z.left.size) (m := z.right.size) z.hom
    exact (congrArg P (edge.symm.trans y)).mpr (unary.{v+1} o)
  have time : S.t = S.u := by
    have w := congrArg (fun z => z.1 (Fin.last n)) f
    change c.val.1 ((Fin.last (n+1)).succAbove (Fin.last n)) = _ at w
    rw [Fin.succAbove_last] at w
    exact w.trans ((lastTime b hb).trans t.symm)
  have d : S.drop := ⟨time,p⟩
  exact ⟨⟨a,.inl ⟨Fin.last _,⟨proper_of_nd c _ d,fun k hk =>
    ((Fin.le_last _).not_gt hk).elim⟩,d,rfl⟩⟩,hb,f⟩

lemma as_cut {b : Cell.{v} n} (a : endSize b.val = 1) {i} (k : Cut b.val i)
    {c j} (w : link b c j) :
    j = i.succ.castSucc ∧ (step c.val i.castSucc).drop ∧ (step c.val i.succ).active := by
  obtain ⟨⟨u,⟨l,h,d,rfl⟩|⟨t,l,_,rfl⟩⟩,_,e⟩ := w
  · induction l using Fin.lastCases with
    | last => exact (end_ne c u d (e ▸ a)).elim
    | cast l =>
      have eq : Cut b.val l := e ▸ cut_face c.val l h
      obtain rfl := k.unique eq
      exact ⟨rfl,d,h.2 _ Fin.castSucc_lt_succ⟩
  have e' : Active b.val := e ▸ active_face c.val t _
  exact (k.1 (e' _)).elim

lemma as_active {b : Cell.{v} n} (a : endSize b.val = 1) (t : Active b.val)
    {i} (k : First b.val i) {c j} (w : link b c j) :
    j = i.castSucc ∧ Active c.val ∧ (step c.val i).vertical := by
  obtain ⟨⟨u,⟨l,h,d,rfl⟩|⟨s,l,v,rfl⟩⟩,_,e⟩ := w
  · induction l using Fin.lastCases with
    | last => exact (end_ne c u d (e ▸ a)).elim
    | cast l =>
      have eq : Cut b.val l := e ▸ cut_face c.val l h
      exact (eq.1 (t _)).elim
  have eq : First b.val l := e ▸ first_face c.val l v
  obtain rfl := k.unique eq
  exact ⟨rfl,s,v⟩

def Single (b : Cell.{v} n) : Prop :=
  ∃ c i, link b c i ∧ (∀ c' i', link b c' i' → c' = c ∧ i' = i) ∧ SingleHorn c.val i

lemma single_cut {b : Cell.{v} n} (a : endSize b.val = 1) (hb : Mixed b) (l : low b)
    {i} (k : Cut b.val i) : Single b := by
  have d : ¬(step b.val i).drop := fun h => l _ ⟨a,.inl ⟨i,k,h,rfl⟩⟩
  obtain ⟨p,q,h,hp,bad,act,hn⟩ := drop_split _ (b.val.1.down.toOrderHom.monotone
    i.castSucc_le_succ) k.1 d
  obtain ⟨x,e,rfl,rfl⟩ := Insertion.insert b.val i p q h
  have nd := around_nd i x (by rw [e]; exact b.property) (fun _ => bad) hn
  let c : Cell.{v} (n+1) := ⟨x,nd⟩
  have u : endSize x = 1 := (face_end x _ (Fin.castSucc_lt_last i.succ).ne).symm.trans
    ((congrArg endSize e).trans a)
  have cut := cut_back x i (by rw [e]; exact k) bad act
  refine ⟨c,i.succ.castSucc,⟨⟨u,.inl ⟨i.castSucc,cut,hp,rfl⟩⟩,hb,e⟩,?_,
    .inl ⟨show 0 < i.succ from Fin.succ_pos _,Fin.castSucc_lt_last _⟩⟩
  intro y j w
  obtain ⟨rfl',d',a'⟩ := as_cut a k w
  subst j
  have H := joins_face y.val i
  rw [w.2.2] at H
  have z := H.drop_unique h d' a' hp act
  exact ⟨Subtype.ext (around_eq i (w.2.2.trans e.symm) z.1 z.2),rfl⟩

lemma single_inner {b : Cell.{v} n} (a : endSize b.val = 1) (hb : Mixed b) (l : low b)
    (t : Active b.val) (i : Fin n) (k : First b.val i.succ) : Single b := by
  have d : ¬(step b.val i).vertical := fun h => l _ ⟨a,.inr ⟨t,i,h,rfl⟩⟩
  obtain ⟨p,q,h,hp,hn,v⟩ := vertical_split (step b.val i)
    (k.2 _ Fin.castSucc_lt_succ) k.1 (t i) d
  obtain ⟨x,e,rfl,rfl⟩ := Insertion.insert b.val i p q h
  have nd := around_nd i x (by rw [e]; exact b.property) hn (by
    intro w _
    exact absurd (v.1.symm.trans (w.1.trans v.2.1)) (by decide))
  let c : Cell.{v} (n+1) := ⟨x,nd⟩
  have u : endSize x = 1 := (face_end x _ (Fin.castSucc_lt_last i.succ).ne).symm.trans
    ((congrArg endSize e).trans a)
  have act := active_back x i (by rw [e]; exact t) hp v.2.2.2
  refine ⟨c,i.succ.castSucc,⟨⟨u,.inr ⟨act,i.succ,v,rfl⟩⟩,hb,e⟩,?_,
    .inl ⟨show 0 < i.succ from Fin.succ_pos _,Fin.castSucc_lt_last _⟩⟩
  intro y j w
  obtain ⟨eq,_,v'⟩ := as_active a t k w
  subst j
  have H := joins_face y.val i
  rw [w.2.2] at H
  have z := H.vertical_unique h v' v
  exact ⟨Subtype.ext (around_eq i (w.2.2.trans e.symm) z.1 z.2),rfl⟩

lemma active_interval {m} (y : Raw.{v} m) (a : Active y)
    (i j : Fin (m+1)) (h : i ≤ j) : (seg y i j h).active := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl := le_antisymm h (Fin.zero_le _)
    rw [refl_seg]
    exact fun k => ⟨k,rfl⟩
  | succ j ih =>
    rcases h.lt_or_eq with lt|eq
    · have le := Fin.le_castSucc_iff.mpr lt
      have u := ih le
      have w : Joins (seg y i j.succ h) (seg y i j.castSucc le) (step y j) :=
        ⟨_,_,_,_,_,_,_,_,y.1.down.toOrderHom.monotone le,
          y.1.down.toOrderHom.monotone j.castSucc_le_succ,rfl,rfl,
          seg_comp y le j.castSucc_le_succ⟩
      exact w.active u (a j)
    subst i
    rw [refl_seg]
    exact fun k => ⟨k,rfl⟩

def prepend (b : Raw.{v} n) : Raw.{v} (n+1) :=
  let f : Fin (n+2) → Fin 3 := Fin.cons 0 fun i => b.1 i
  let t : Fin (n+2) →o Fin 3 := ⟨f, Fin.monotone_iff_le_succ.mpr (by
    intro i
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i => exact b.1.down.toOrderHom.monotone i.castSucc_le_succ)⟩
  (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk t),
    ComposableArrows.precomp b.2 (𝟙 _))

lemma pre_face (b : Raw.{v} n) : Prism.δ 0 (prepend b) = b := by
  apply Prod.ext
  · apply ULift.ext
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    rfl
  · rfl

lemma pre_vert (b : Raw.{v} n) (t : b.1 0 = 1) : (step (prepend b) 0).vertical :=
  ⟨rfl,t,Projection.identity,fun k => ⟨k,rfl⟩⟩

lemma vert_eq (s : Step) (h : s.vertical) : s = ⟨0,1,s.b,s.b,some⟩ := by
  obtain ⟨t,u,k,l,f⟩ := s
  have t0 : t = 0 := h.1
  have u1 : u = 1 := h.2.1
  obtain ⟨e,w⟩ := Projection.total h.2.2.1 h.2.2.2
  change k = l at e
  subst t u k
  have eq : f = some := eq_of_heq w
  subst f
  rfl

lemma pre_unique {b : Raw.{v} n} {y : Raw.{v} (n+1)} (k : b.1 0 = 1)
    (e : Prism.δ 0 y = b) (v : (step y 0).vertical) : y = prepend b := by
  apply eq_of_steps
  intro j
  induction j using Fin.cases with
  | zero =>
    have he : (step y 0).b = (step (prepend b) 0).b :=
      congrArg (fun z => (z.2.obj 0).size) (e.trans (pre_face b).symm)
    exact (vert_eq _ v).trans ((congrArg (fun r => Step.mk 0 1 r r some) he).trans
      (vert_eq _ (pre_vert b k)).symm)
  | succ i =>
    rw [← after y 0 i (Fin.zero_le _),← after (prepend b) 0 i (Fin.zero_le _),e,pre_face]

lemma single_outer {b : Cell.{v} n} (a : endSize b.val = 1) (hb : Mixed b)
    (t : Active b.val) (k : First b.val 0) : Single b := by
  have v := pre_vert b.val k.1
  have act : Active (prepend b.val) := by
    intro i
    induction i using Fin.cases with
    | zero => exact v.2.2.2
    | succ i =>
      rw [← after _ 0 i (Fin.zero_le _),pre_face]
      exact t i
  have nd : prepend b.val ∈ Prism.nonDegenerate (n+1) := by
    apply nd_of_steps
    intro i
    induction i using Fin.cases with
    | zero =>
      intro d
      exact (absurd (v.1.symm.trans (d.1.trans v.2.1)) (by decide))
    | succ i =>
      rw [← after _ 0 i (Fin.zero_le _),pre_face]
      exact proper_of_nd b _
  let c : Cell.{v} (n+1) := ⟨_,nd⟩
  have u : endSize c.val = 1 := (face_end c.val 0 (Fin.castSucc_lt_last (0 : Fin (n+1))).ne).symm.trans
    ((congrArg endSize (pre_face b.val)).trans a)
  have h : link b c 0 := ⟨⟨u,.inr ⟨act,0,v,rfl⟩⟩,hb,pre_face _⟩
  refine ⟨c,0,h,?_,.inr ⟨rfl,rfl,k.1,lastTime c (valid h).2.2.1,?_,u,
    active_interval c.val act _ _ (Fin.le_last _)⟩⟩
  · intro y j w
    obtain ⟨e,_,v'⟩ := as_active a t k w
    subst j
    exact ⟨Subtype.ext (pre_unique k.1 w.2.2 v'),rfl⟩
  · refine ComposableArrows.ext₁ rfl rfl ?_
    let f := 𝟙 (b.val.2.obj 0)
    exact ((Category.id_comp (f ≫ 𝟙 _)).trans (Category.comp_id f)).symm

lemma shapes : data.{v}.Shapes := by
  intro n b h l
  by_cases a : endSize b.val = 1
  · right
    change Single b
    by_cases t : Active b.val
    · obtain ⟨i,k⟩ := first_exists h
      induction i using Fin.cases with
      | zero => exact single_outer a h t k
      | succ i => exact single_inner a h l t i k
    obtain ⟨i,k⟩ := cut_exists t
    exact single_cut a h l k
  exact Or.inl (outputs data b h a (terminal_link h a))

end Blocks
end Matching

theorem prismOrder : Nonempty PrismOrder.{v} :=
  ⟨Matching.Blocks.data.order Matching.Blocks.shapes⟩

end GeoVolumeTwo.MotDay.Restriction.Graded

