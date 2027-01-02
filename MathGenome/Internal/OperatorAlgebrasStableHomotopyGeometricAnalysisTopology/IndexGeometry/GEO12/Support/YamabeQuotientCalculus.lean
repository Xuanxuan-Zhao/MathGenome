import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeQuotientCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeGreenC2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeTimeIntegrals
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.Yamabe.SliceData.QuotientCalculus
open Geometry Parabolic.Systems TimeIntegrals Support.YamabeTimeIntegrals

section Algebra
variable {α β : Type}
lemma conv_map (f g : List β → ℝ) (e : α → β) (h : List α) :
    conv f g (h.map e) = conv (fun l => f (l.map e)) (fun l => g (l.map e)) h := by
  induction h generalizing f g with
  | nil => rfl
  | cons a h ih => simp only [List.map_cons, conv, ih]

def changeSlots (d : α → α) (F : List α → ℝ) (h : List α) :=
  ∑ i : Fin h.length, F (h.set i.val (d (h.get i)))

lemma change_cons (d : α → α) (F : List α → ℝ) (a : α) (h : List α) :
    changeSlots d F (a :: h) = F (d a :: h) + changeSlots d (fun l => F (a :: l)) h := by
  simp [changeSlots, Fin.sum_univ_succ]

def total (w : α) (k : ℝ) (d : α → α) (F : List α → ℝ) (h : List α) :=
  F (w :: h) + k * changeSlots d F h

lemma conv_add (F G H : List α → ℝ) (k : ℝ) (h : List α) :
    conv (fun l => F l + k * G l) H h = conv F H h + k * conv G H h ∧
    conv H (fun l => F l + k * G l) h = conv H F h + k * conv H G h := by
  induction h generalizing F G H with
  | nil => simp only [conv]; constructor <;> ring
  | cons a h ih =>
    constructor
    · simp only [conv, (ih _ _ _).1]; ring
    · simp only [conv, (ih _ _ _).2]; ring

lemma change_conv (d : α → α) (F G : List α → ℝ) (h : List α) :
    changeSlots d (conv F G) h =
      conv (changeSlots d F) G h + conv F (changeSlots d G) h := by
  induction h generalizing F G with
  | nil => simp [changeSlots,conv]
  | cons a h ih =>
    have e : changeSlots d (fun l => conv F G (a :: l)) h =
        changeSlots d (conv (fun l => F (a :: l)) G) h +
        changeSlots d (conv F (fun l => G (a :: l))) h := by
      simp only [changeSlots,conv,Finset.sum_add_distrib]
    rw [change_cons,e,ih,ih]
    have add (A B C : List α → ℝ) :
        conv (fun l => A l + B l) C h = conv A C h + conv B C h ∧
        conv C (fun l => A l + B l) h = conv C A h + conv C B h := by
      simpa using conv_add A B C 1 h
    simp only [conv, change_cons, (add _ _ _).1, (add _ _ _).2]
    ring

lemma total_conv (w : α) (k : ℝ) (d : α → α) (F G : List α → ℝ) (h : List α) :
    total w k d (conv F G) h =
      conv (total w k d F) G h + conv F (total w k d G) h := by
  unfold total
  rw [change_conv,conv,(conv_add _ _ _ _ _).1,(conv_add _ _ _ _ _).2]
  ring

variable {I : Set ℝ} {t : ℝ} {S : Prop}
def Rule (S : Prop) (I : Set ℝ) (t : ℝ) (f : ℝ → ℝ) (v : ℝ) :=
  HasDerivWithinAt f v I t ∧ (S → ContDiffOn ℝ ∞ f I)

variable {f g : ℝ → ℝ} {u v : ℝ}
lemma Rule.congr (hf : Rule S I t f u) (ht : t ∈ I) (e : EqOn g f I) (h : v = u) :
    Rule S I t g v := by
  subst v
  exact ⟨hf.1.congr e (e ht),fun hs => (hf.2 hs).congr e⟩

lemma Rule.add (hf : Rule S I t f u) (hg : Rule S I t g v) :
    Rule S I t (fun s => f s + g s) (u+v) :=
  ⟨hf.1.add hg.1,fun hs => (hf.2 hs).add (hg.2 hs)⟩

lemma Rule.mul (hf : Rule S I t f u) (hg : Rule S I t g v) :
    Rule S I t (fun s => f s * g s) (u*g t + f t*v) :=
  ⟨hf.1.mul hg.1,fun hs => (hf.2 hs).mul (hg.2 hs)⟩

lemma Rule.cancelAdd (hf : Rule S I t f u)
    (h : Rule S I t (fun s => f s + g s) (u+v)) (ht : t ∈ I) : Rule S I t g v :=
  Rule.congr (f := fun s => (f s + g s) - f s) (u := (u+v)-u)
    ⟨h.1.sub hf.1,fun hs => (h.2 hs).sub (hf.2 hs)⟩ ht (fun _ _ => by ring) (by ring)

lemma Rule.cancelMul (hf : Rule S I t f u)
    (h : Rule S I t (fun s => f s * g s) (u*g t + f t*v)) (ht : t ∈ I)
    (hn : ∀ s ∈ I, f s ≠ 0) : Rule S I t g v := by
  refine Rule.congr ⟨h.1.div hf.1 (hn t ht),fun hs => (h.2 hs).div (hf.2 hs) hn⟩ ht ?_ ?_
  · intro s hs
    simp [hn s hs]
  · have := hn t ht
    field_simp
    <;> ring

abbrev Family (α : Type) := ℝ → List α → ℝ
def prodRule (S : Prop) (I : Set ℝ) (t : ℝ) (F G : Family α)
    (A B : List α → ℝ) (h : List α) :=
  Rule S I t (fun s => conv (F s) (G s) h) (conv A (G t) h + conv (F t) B h)

open List in
lemma forward (F G : Family α) (A B : List α → ℝ) (h : List α) (ht : t ∈ I)
    (hf : ∀ l, l <+ h → Rule S I t (fun s => F s l) (A l))
    (hg : ∀ l, l <+ h → Rule S I t (fun s => G s l) (B l)) :
    prodRule S I t F G A B h := by
  induction h generalizing F G A B with
  | nil => exact (hf [] (List.Sublist.refl _)).mul (hg [] (List.Sublist.refl _))
  | cons a h ih =>
    have L := ih (fun s l => F s (a::l)) G (fun l => A (a::l)) B
      (fun l hl => hf _ (hl.cons₂ a)) (fun l hl => hg _ (hl.cons a))
    have H := ih F (fun s l => G s (a::l)) A (fun l => B (a::l))
      (fun l hl => hf _ (hl.cons a)) (fun l hl => hg _ (hl.cons₂ a))
    unfold prodRule at *
    exact (L.add H).congr ht (fun _ _ => rfl) (by simp only [conv]; ring)

open List in
lemma backward (F G : Family α) (A B : List α → ℝ) (h : List α) (ht : t ∈ I)
    (hn : ∀ s ∈ I, F s [] ≠ 0)
    (hf : ∀ l, l <+ h → Rule S I t (fun s => F s l) (A l))
    (hg : ∀ l, l <+ h → l.length < h.length → Rule S I t (fun s => G s l) (B l))
    (hp : prodRule S I t F G A B h) :
    Rule S I t (fun s => G s h) (B h) := by
  induction h generalizing G B with
  | nil => exact (hf [] (List.Sublist.refl _)).cancelMul hp ht hn
  | cons a h ih =>
    have L := forward (fun s l => F s (a::l)) G (fun l => A (a::l)) B h ht
      (fun l hl => hf _ (hl.cons₂ a))
      (fun l hl => hg _ (hl.cons a) (Nat.lt_succ_of_le hl.length_le))
    apply ih (fun s l => G s (a::l)) (fun l => B (a::l))
      (fun l hl => hf _ (hl.cons a))
      (fun l hl hu => hg _ (hl.cons₂ a) (Nat.succ_lt_succ hu))
    unfold prodRule at *
    apply L.cancelAdd _ ht
    exact hp.congr ht (fun _ _ => rfl) (by simp only [conv]; ring)

def Chain (S : Prop) (I : Set ℝ) (t : ℝ) (p : α → Prop) (w : α) (k : ℝ)
    (d : α → α) (F : Family α) :=
  ∀ h, (∀ x ∈ h, p x) → Rule S I t (fun s => F s h) (total w k d (F t) h)

variable {p : α → Prop} {w : α} {k : ℝ} {d : α → α} {F G H : Family α}

lemma Chain.prod (hf : Chain S I t p w k d F) (hg : Chain S I t p w k d G) (ht : t ∈ I) :
    Chain S I t p w k d (fun s => conv (F s) (G s)) := by
  intro h hh
  have L := forward F G (total w k d (F t)) (total w k d (G t)) h ht
    (fun l hl => hf l (fun x hx => hh x (hl.subset hx)))
    (fun l hl => hg l (fun x hx => hh x (hl.subset hx)))
  rw [total_conv]
  exact L

lemma Chain.quot (hf : Chain S I t p w k d F) (he : Chain S I t p w k d H) (ht : t ∈ I)
    (hw : p w) (hd : ∀ a, p a → p (d a))
    (hn : ∀ s ∈ I, F s [] ≠ 0)
    (eq : ∀ s ∈ I, ∀ h, (∀ x ∈ h, p x) → conv (F s) (G s) h = H s h) :
    Chain S I t p w k d G := by
  intro h hh
  induction h using WellFounded.induction (measure (@List.length α)).wf with
  | h h ih =>
    refine backward F G (total w k d (F t)) (total w k d (G t)) h ht hn
      (fun l hl => hf l (fun x hx => hh x (hl.subset hx)))
      (fun l hl hlt => ih l hlt (fun x hx => hh x (hl.subset hx))) ?_
    unfold prodRule
    rw [← total_conv]
    refine (he h hh).congr ht (fun s hs => eq s hs h hh) ?_
    unfold total changeSlots
    rw [eq t ht _ (List.forall_mem_cons.mpr ⟨hw,hh⟩)]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    apply eq t ht
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact hh _ hx
    · exact hd _ (hh _ (List.get_mem _ _))
end Algebra

lemma Rule.scale {I : Set ℝ} {t : ℝ} {S : Prop} {f : ℝ → ℝ} {v : ℝ}
    (hf : Rule S I t f v) (r : ℝ) :
    Rule S I t (fun s => r * f s) (r*v) :=
  ⟨hf.1.const_mul r,fun hs => contDiffOn_const.mul (hf.2 hs)⟩

lemma constantRule {I : Set ℝ} {t : ℝ} {S : Prop} (r : ℝ) :
    Rule S I t (fun _ => r) 0 :=
  ⟨hasDerivWithinAt_const _ _ _,fun _ => contDiffOn_const⟩

variable {M : Manifold} (hc : Closed M) (hn : 3 ≤ M.dim) (ne : Nonempty M)
  (P : ChartPartition M) (g : RiemannianMetric M)

def B (u v : M → ℝ) := integral P g (fun x =>
  a M.dim * g.g x (gradient g u x) (gradient g v x) + scalar g x * u x * v x)

lemma B_sym (u v : M → ℝ) : B P g u v = B P g v u := by
  unfold B
  congr 1
  funext x
  rw [g.symm]
  ring

lemma E_nil (u : M → ℝ) : E P g u [] = B P g u u := by
  simp only [E,energy,B,sq,mul_assoc]

include hc hn ne in
lemma E_one {u v : M → ℝ} (hu : Regular u) (hv : Regular v) :
    E P g u [v] = 2 * B P g u v := by
  rw [E,B, GreenC2.identity hc hn ne g P u v hu hv]

abbrev Curve (M : Manifold) := ℝ → M → ℝ
def pull (A : (M → ℝ) → List (M → ℝ) → ℝ) (u : Curve M) : Family (Curve M) :=
  fun s h => A (u s) (h.map fun f => f s)

section Time
variable {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
  {u : Curve M} (hu : Joint (Icc a b) u)
  (hp : ∀ s ∈ Icc a b, ∀ x, 0 < u s x)

include hab in
lemma reg {s : ℝ} (hs : s ∈ Icc a b) {v : Curve M} (hv : Joint (Icc a b) v) :
    Regular (v s) :=
  (contMDiffOn_univ.mp (paths hab hv |>.2 s hs)).of_le (by simp)

include hc hn ne hab ht hu hp in
lemma timeD : Chain True (Icc a b) t (Joint (M := M) (Icc a b)) (dot (Icc a b) u) 1
    (dot (Icc a b)) (pull (D P g) u) := by
  intro h hh
  let β := q M.dim - h.length
  let C := ∏ i ∈ Finset.range h.length, (q M.dim - i)
  have eq (l : List (Curve M)) (s : ℝ) :
      pull (D P g) u s l = (∏ i ∈ Finset.range l.length, (q M.dim - i)) *
        moment P g (q M.dim - l.length) u l s := by
    simp [pull,D,moment,List.map_map,Function.comp_def]
  obtain ⟨hs,hd⟩ := moments ne hc hn P g hab β h hu hp hh
  have L : Rule True (Icc a b) t _ _ := ⟨hd t ht,fun _ => hs⟩
  refine (L.scale C).congr ht (fun s _ => eq _ _) ?_
  simp only [total, changeSlots, eq, List.length_set, List.length_cons, Finset.prod_range_succ,
    Nat.cast_add, Nat.cast_one, one_mul, ← Finset.mul_sum, C, β, ← sub_sub]
  ring

include hc hn ne hab ht in
lemma timeB {v w : Curve M} (hv : Joint (Icc a b) v) (hw : Joint (Icc a b) w) :
    Rule True (Icc a b) t (fun s => B P g (v s) (w s))
      (B P g (dot (Icc a b) v t) (w t) + B P g (v t) (dot (Icc a b) w t)) := by
  obtain ⟨hs,hd⟩ := pair ne hc hn P g hab hv hw
  exact ⟨hd t ht,fun _ => hs⟩

include hc hn ne hab ht hu in
lemma timeE : Chain True (Icc a b) t (Joint (M := M) (Icc a b)) (dot (Icc a b) u) 1
    (dot (Icc a b)) (pull (E P g) u) := by
  intro h hh
  have hdu := (paths hab hu).1
  match h with
  | [] =>
    refine (timeB hc hn ne P g hab ht hu hu).congr ht (fun s _ => E_nil P g _) ?_
    simp only [total, changeSlots, pull, List.map_cons, List.map_nil, List.length_nil,
      Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    rw [E_one hc hn ne P g (reg hab ht hu) (reg hab ht hdu), B_sym P g (u t)]
    ring
  | [v] =>
    have hv := hh v (by simp)
    refine ((timeB hc hn ne P g hab ht hu hv).scale 2).congr ht
      (fun s hs => E_one hc hn ne P g (reg hab hs hu) (reg hab hs hv)) ?_
    simp only [total, change_cons]
    simp only [ pull, List.map_cons, List.map_nil, changeSlots,
      List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul]
    rw [E_one hc hn ne P g (reg hab ht hu) (reg hab ht (paths hab hv).1)]
    rw [E]; unfold B
    ring
  | [v,w] =>
    refine ((timeB hc hn ne P g hab ht (hh v (by simp)) (hh w (by simp))).scale 2).congr ht
      (fun _ _ => rfl) ?_
    simp only [total, change_cons]
    simp only [ pull, List.map_cons, List.map_nil, changeSlots,
      List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul,E,B]
    ring
  | v::w::z::l =>
    refine (constantRule 0).congr ht (fun _ _ => rfl) ?_
    simp only [total, change_cons, pull, List.map_cons, E]
    simp [changeSlots,E]

include hab ht hu in
lemma timeV (x : M) : Chain False (Icc a b) t (Joint (M := M) (Icc a b)) (dot (Icc a b) u) 1
    (dot (Icc a b)) (pull (fun v => V v x) u) := by
  intro h hh
  match h with
  | [] =>
    simp [total,changeSlots,pull,V]
    exact ⟨along hab hu ht x,False.elim⟩
  | [v] =>
    simp [total,changeSlots,pull,V]
    exact ⟨along hab (hh v (by simp)) ht x,False.elim⟩
  | v::w::l =>
    simp only [total, change_cons, pull, List.map_cons,V]
    simp [changeSlots,V]
    exact constantRule 0
end Time

open List in
lemma joint_conv {α : Type} {I : Set ℝ} (F : ℝ → M → List α → ℝ)
    (G : Family α) (h : List α)
    (hf : ∀ l, l <+ h → Joint I (fun s x => F s x l))
    (hg : ∀ l, l <+ h → ContDiffOn ℝ ∞ (fun s => G s l) I) :
    Joint I (fun s x => conv (F s x) (G s) h) := by
  induction h generalizing F G with
  | nil =>
    have fst : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ Prod.fst (I ×ˢ (univ : Set M)) := contMDiff_fst.contMDiffOn
    have H := (hg [] (Sublist.refl _)).contMDiffOn.comp
      fst (fun _ h => h.1)
    exact ContMDiffOn.mul (hf [] (Sublist.refl _)) H
  | cons a h ih =>
    exact ContMDiffOn.add
      (ih (fun s x l => F s x (a::l)) G (fun l hl => hf _ (hl.cons₂ a))
        (fun l hl => hg _ (hl.cons a)))
      (ih F (fun s l => G s (a::l)) (fun l hl => hf _ (hl.cons a))
        (fun l hl => hg _ (hl.cons₂ a)))

variable {J : Tower (line M)} {R : (M → ℝ) → List (M → ℝ) → ℝ}
  (val : Values P g J R)
  (pos : ∀ u : M → ℝ, Continuous u → (∀ x, 0 < u x) → 0 < denominator P g u)

lemma D_nil (u : M → ℝ) : D P g u [] = denominator P g u := by
  simp [D,denominator]

include hc hn ne val pos in
lemma timeR {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) {u : Curve M}
    (hu : Joint (Icc a b) u) (hp : ∀ s ∈ Icc a b, ∀ x, 0 < u s x) :
    Chain True (Icc a b) t (Joint (M := M) (Icc a b)) (dot (Icc a b) u) 1
      (dot (Icc a b)) (pull R u) := by
  apply (timeD hc hn ne P g hab ht hu hp).quot (timeE hc hn ne P g hab ht hu) ht
    (paths hab hu).1 (fun _ h => (paths hab h).1)
  · intro s hs
    simp only [pull,List.map_nil,D_nil]
    exact (pos _ (reg hab hs hu).continuous (hp s hs)).ne'
  intro s hs h hh
  unfold pull
  rw [← conv_map]
  refine (val _ _ (reg hab hs hu) (hp s hs) ?_).1
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  exact reg hab hs (hh _ hw)

def coeff (n m : ℕ) := if m = 0 then c n else 0

include val in
lemma lift_eq {a b : ℝ} (hab : a < b) {u : Curve M}
    (hu : Joint (Icc a b) u) (hp : ∀ s ∈ Icc a b, ∀ x, 0 < u s x)
    (m : ℕ) (h : List (Curve M)) (hh : ∀ v ∈ h, Joint (Icc a b) v)
    (s : ℝ) (hs : s ∈ Icc a b) (x : M) :
    liftTower J m u h s x = coeff M.dim m *
      conv (pull (fun v => V v x) u s) (pull R u s) h := by
  have H := (val _ (h.map fun v => v s) (reg hab hs hu) (hp s hs) (by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact reg hab hs (hh _ hw))).2 s x
  unfold pull
  rw [← conv_map]
  cases m with
  | zero => exact H.1
  | succ m => rw [show coeff M.dim (m+1) = 0 by simp [coeff],zero_mul]; exact H.2 m

include hc hn ne val pos in
lemma compatible (G : Background (line M))
    (smooth : ∀ I (v : Curve M), SmoothPath (E := line M) I v ↔ Joint I v)
    (dt : ∀ I (v : Curve M) t x, timeDerivative (E := line M) I v t x =
      derivWithin (fun s => v s x) I t)
    (adm : ∀ t (u : M → ℝ), admissible G (data g) t u ↔ ∀ x, 0 < u x) :
    TimeCompatible G (data g) J := by
  intro a b hab I u hu hp m h hh
  have hu' := (smooth _ _).mp hu
  have hp' := fun s hs => (adm _ _).mp (hp s hs)
  have hh' : ∀ v ∈ h, Joint I v := fun v hv => (smooth _ _).mp (hh v hv)
  have eq := lift_eq P g val hab hu' hp'
  constructor
  · apply (smooth _ _).mpr
    have cr := timeR hc hn ne P g val pos hab (left_mem_Icc.mpr hab.le) hu' hp'
    have L := joint_conv (I := I) (fun s x => pull (fun v => V v x) u s) (pull R u) h
      (by
        intro l hl
        match l with
        | [] => exact hu'
        | [v] => exact hh' v (hl.subset (by simp))
        | _::_::_ => exact contMDiffOn_const)
      (fun l hl => (cr l (fun x hx => hh' _ (hl.subset hx))).2 trivial)
    unfold Joint at *
    exact (ContMDiffOn.mul (contMDiffOn_const (c := coeff M.dim m)) L).congr
      (fun z hz => eq m h hh' _ hz.1 _)
  intro t ht
  funext x
  have cr := timeR hc hn ne P g val pos hab ht hu' hp'
  have cr' : Chain False I t (Joint (M := M) I) (dot I u) 1 (dot I) (pull R u) :=
    fun l hl => ⟨(cr l hl).1,False.elim⟩
  have H := (((timeV hab ht hu' x).prod cr' ht) h hh').scale (coeff M.dim m)
  have de : timeDerivative (E := line M) I = dot (M := M) I :=
    funext fun v => funext fun s => funext fun z => dt _ v s z
  rw [dt, de]
  have dH := H.1.congr (f₁ := fun s => liftTower J m u h s x)
    (fun s hs => eq m h hh' s hs x) (eq m h hh' t ht x)
  rw [dH.derivWithin (uniqueDiffOn_Icc hab t ht)]
  simp only [Pi.add_apply,Finset.sum_apply]
  rw [eq (m+1) h hh' t ht x,eq m _ (List.forall_mem_cons.mpr ⟨(paths hab hu').1,hh'⟩) t ht x]
  simp only [total,changeSlots,one_mul,mul_add,Finset.mul_sum,
    show coeff M.dim (m+1) = 0 by simp [coeff],zero_mul,zero_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (eq m _ (replaced_joint hab hh' i) t ht x).symm

section Affine
variable {u w : M → ℝ} (hu : Regular u) (hw : Regular w)
  {a b y : ℝ} (hy : y ∈ Icc a b)

include hu hw in
lemma lineReg (s : ℝ) : Regular (u + s • w) :=
  ContMDiff.add hu (ContMDiff.mul (contMDiff_const (c := s)) hw)

open GreenC2
open private gradient_C1 divergence_C1 linearity from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeGreenC2

include hc hn ne hu hw in
lemma B_line {v : M → ℝ} (hv : Regular v) (s : ℝ) :
    B P g v (u + s • w) = B P g v u + s * B P g v w := by
  have hl : Continuous (L₀ g v) :=
    (continuous_const.mul (divergence_C1 g hc P (gradient_C1 g hv)).2.1).add
      ((Conformal.smooth_cont (Conformal.scalar_smooth g)).mul hv.continuous)
  unfold B
  rw [GreenC2.identity hc hn ne g P v _ hv (lineReg hu hw s),
      GreenC2.identity hc hn ne g P v _ hv hu,GreenC2.identity hc hn ne g P v _ hv hw,
      ← linearity g hc P (u := fun x => L₀ g v x * u x) (v := fun x => L₀ g v x * w x) (hl.mul hu.continuous) (hl.mul hw.continuous) s]
  congr 1
  funext x
  simp [mul_add,mul_left_comm]

include hc hn ne hu hw hy in
lemma affineE : Chain False (Icc a b) y (Regular (M := M)) w 0 id
    (fun s => E P g (u + s • w)) := by
  intro h hh
  simp only [total,zero_mul,add_zero]
  have hL {v : M → ℝ} (hv : Regular v) := B_line hc hn ne P g hu hw hv
  have hs := hasDerivAt_id' y
  match h with
  | [] =>
    have e (s : ℝ) : E P g (u + s • w) [] =
        B P g u u + s * B P g u w + s * (B P g u w + s * B P g w w) := by
      rw [E_nil,hL (lineReg hu hw s), B_sym P g _ u, B_sym P g _ w,
        hL hu,hL hw,B_sym P g w u]
    simp_rw [e]
    rw [E_one hc hn ne P g (lineReg hu hw y) hw, B_sym P g (u + y • w) w,hL hw,B_sym P g w u]
    refine ⟨HasDerivAt.hasDerivWithinAt ?_,False.elim⟩
    convert (((hs.mul_const (B P g u w)).const_add (B P g u u)).add
      (hs.mul ((hs.mul_const (B P g w w)).const_add (B P g u w)))) using 1
    ring
  | [v] =>
    have hv := hh v (by simp)
    have e (s : ℝ) : E P g (u + s • w) [v] = 2 * (B P g v u + s * B P g v w) := by
      rw [E_one hc hn ne P g (lineReg hu hw s) hv,B_sym,hL hv]
    simp_rw [e]
    change Rule _ _ _ _ (2 * B P g w v)
    rw [B_sym P g w v]
    refine ⟨HasDerivAt.hasDerivWithinAt ?_,False.elim⟩
    simpa using (((hs.mul_const (B P g v w)).const_add (B P g v u)).const_mul 2)
  | v::z::l =>
    cases l <;> exact constantRule _

lemma affineV (x : M) : Chain False (Icc a b) y (Regular (M := M)) w 0 id
    (fun s => V (u + s • w) x) := by
  intro h _
  simp only [total,zero_mul,add_zero]
  match h with
  | [] =>
    refine ⟨HasDerivAt.hasDerivWithinAt ?_,False.elim⟩
    simpa [V] using (((hasDerivAt_id' y).mul_const (w x)).const_add (u x))
  | _::l => cases l <;> exact constantRule _

include hc hu hw hy in
lemma affineD (hp : ∀ s ∈ Icc a b, ∀ x, 0 < u x + s * w x) :
    Chain False (Icc a b) y (Regular (M := M)) w 0 id (fun s => D P g (u + s • w)) := by
  intro h hh
  let β := q M.dim - h.length
  let A := fun x => (h.map (fun v => v x)).prod
  have ha : Continuous A := by
    unfold A
    induction h with
    | nil => simp only [List.map_nil,List.prod_nil]; exact continuous_const
    | cons v l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (hh v (by simp)).continuous.mul (ih fun x hx => hh _ (List.mem_cons_of_mem _ hx))
  let F := fun (s : ℝ) (x : M) => (u x + s * w x) ^ β * A x
  let K := fun (s : ℝ) (x : M) => (u x + s * w x) ^ (β - 1) * (w x * A x)
  have he : Continuous (fun z : ℝ × M => u z.2 + z.1 * w z.2) :=
    (hu.continuous.comp continuous_snd).add (continuous_fst.mul (hw.continuous.comp continuous_snd))
  have pow (r : ℝ) : CSlab (Icc a b) (fun s x => (u x + s * w x)^r) :=
    he.continuousOn.rpow_const (fun z hz => Or.inl (hp _ hz.1 z.2).ne')
  have hf : CSlab (Icc a b) F := (pow β).mul (ha.comp continuous_snd).continuousOn
  have hk : CSlab (Icc a b) K := (pow (β-1)).mul
    ((hw.continuous.mul ha).comp continuous_snd).continuousOn
  have H := integrate hc P g hf (v := fun s x => β * K s x)
    (continuousOn_const.mul hk) (by
      intro s hs x
      apply HasDerivAt.hasDerivWithinAt
      convert ((((hasDerivAt_id' s).mul_const (w x)).const_add (u x)).rpow_const
        (p := β) (Or.inl (hp s hs x).ne')).mul_const (A x) using 1
      unfold K
      ring) y hy
  have eq : integral P g (fun x => β * K y x) = β * integral P g (K y) := by
    unfold integral
    simp only [mul_assoc, MeasureTheory.integral_const_mul, tsum_mul_left]
  rw [eq] at H
  simp only [total,zero_mul,add_zero,D,List.length_cons,Finset.prod_range_succ,
    Nat.cast_add,Nat.cast_one,← sub_sub,List.map_cons,List.prod_cons,mul_assoc]
  exact ⟨H.const_mul _,False.elim⟩

include hc hn ne hu hw val pos in
lemma affine (r : ℝ) (x : M) (h : List (M → ℝ)) (hh : ∀ v ∈ h, Regular v)
    (y : ℝ) (hp : ∀ x, 0 < u x + y * w x) :
    HasDerivAt (fun s : ℝ => J 0 r (u + s • w) h x)
      (J 0 r (u + y • w) (w :: h) x) y := by
  let : CompactSpace M := hc.1
  have he : Continuous (fun z : ℝ × M => u z.2 + z.1 * w z.2) :=
    (hu.continuous.comp continuous_snd).add (continuous_fst.mul (hw.continuous.comp continuous_snd))
  obtain ⟨U,W,ho,_,hU,hW,sub⟩ := generalized_tube_lemma (isCompact_singleton (x := y))
    (isCompact_univ (X := M)) (isOpen_lt continuous_const he) (by
      rintro ⟨s,z⟩ ⟨hs,_⟩
      change s = y at hs
      subst s
      exact hp z)
  obtain ⟨l,b,hy,hm,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds (hU (mem_singleton y)))
  have hpos (s) (h : s ∈ Icc l b) (z : M) : 0 < u z + s * w z :=
    sub (show (s,z) ∈ U ×ˢ W from ⟨hs h,hW trivial⟩)
  have ev (s) (h : s ∈ Icc l b) := val (u + s • w)
  have hr : Chain False (Icc l b) y (Regular (M := M)) w 0 id (fun s => R (u + s • w)) := by
    apply (affineD hc P g hu hw hy hpos).quot (affineE hc hn ne P g hu hw hy) hy hw
      (fun _ h => h)
    · intro s h
      rw [D_nil]
      exact (pos _ (lineReg hu hw s).continuous (hpos s h)).ne'
    exact fun s h l hl => (ev s h l (lineReg hu hw s) (hpos s h) hl).1
  have H := (((affineV (u := u) x).prod hr hy) h hh).scale (c M.dim)
  apply HasDerivWithinAt.hasDerivAt _ hm
  refine (H.congr (g := fun s => J 0 r (u + s • w) h x) hy
    (fun s hs => ((ev s hs h (lineReg hu hw s) (hpos s hs) hh).2 r x).1) ?_).1
  simp only [total,zero_mul,add_zero]
  exact ((ev y hy _ (lineReg hu hw y) hp (List.forall_mem_cons.mpr ⟨hw,hh⟩)).2 r x).1
end Affine

theorem rules : result := by
  intro M hc hn ne P g J R val pos
  constructor
  · intro r x u w h hu hw hh y hp
    exact affine hc hn ne P g val pos hu hw r x h hh y hp
  · exact compatible hc hn ne P g val pos

end IndexGeometry.GEO12.Yamabe.SliceData.QuotientCalculus
