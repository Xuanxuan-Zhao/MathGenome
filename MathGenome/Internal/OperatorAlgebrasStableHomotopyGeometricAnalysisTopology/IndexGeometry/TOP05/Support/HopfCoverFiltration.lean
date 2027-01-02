import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfCoverFiltration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfCoverBasis
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries
open HopfRestrictionSpec Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (A : Tables p I) {U V : SpaceLetter p I}
lemma differential_scalar (a : ZMod p) (x : List I → ZMod p) (w : List I) :
    differential A (fun l => a * x l) w = a * differential A x w := by
  induction w generalizing x with
  | nil => simp [differential]
  | cons i l ih =>
    cases l with
    | nil => simp [differential]
    | cons j w =>
      rw [differential, differential, ih (fun l => x (i :: l)), mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

lemma diff_sub (x y : List I → ZMod p) (w : List I) :
    differential A (fun l => x l - y l) w = differential A x w - differential A y w := by
  induction w generalizing x y with
  | nil => simp [differential]
  | cons i l ih =>
    cases l with
    | nil => simp [differential]
    | cons j w =>
      rw [differential, differential, differential, ih (fun u => x (i :: u)) (fun u => y (i :: u))]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring

lemma cobar_add (x y : List I → ZMod p) (w : List I) :
    differential A (fun l => x l + y l) w = differential A x w + differential A y w := by
  have h := diff_sub A (fun l => x l + y l) y w
  simpa using (sub_eq_iff_eq_add.mp h.symm)
def diffEnd (A : Tables p I) : Module.End (ZMod p) (List I → ZMod p) where
  toFun := differential A
  map_add' x y := funext (cobar_add A x y)
  map_smul' a x := funext (differential_scalar A a x)
omit [Fintype I] in
lemma Invisible_Forms (V : SpaceLetter p I) (s : ℕ) : Invisible A ≤ Forms A V s := by
  intro x hx
  refine ⟨?_,fun w hn h => (h (hx w hn)).elim⟩
  intro u v hu hv
  convert V.zero_mem using 1
  ext i
  by_cases h : i = A.e
  · simp [strip,h]
  simp [strip,h,hx _ (by simp [hu,hv,Ne.symm h] : A.e ∉ u ++ i :: v)]
variable {A} {x y : Co p I} {r s t n m j : ℕ} {G : Generator A U V}
lemma prod_unit (ha : Hopf A) (i j : I) (h : i ≠ A.e ∨ j ≠ A.e) : A.m i j A.e = 0 := by
  by_contra hn
  have hd := ha.mul_deg i j _ hn
  rw [de ha] at hd
  rcases h with h | h
  · exact h ((ha.connected _).mp (by omega))
  · exact h ((ha.connected _).mp (by omega))
omit [Fintype I] [DecidableEq I] in
lemma inv_cup_left (h : x ∈ Invisible A) (s : ℕ) (y : Co p I) :
    cup s x y ∈ Invisible A := by
  intro w hw
  rw [cup,h _ (fun e => hw (List.mem_of_mem_take e)),zero_mul]

omit [Fintype I] [DecidableEq I] in
lemma inv_cup_right (h : y ∈ Invisible A) (s : ℕ) (x : Co p I) :
    cup s x y ∈ Invisible A := by
  intro w hw
  rw [cup,h _ (fun e => hw (List.mem_of_mem_drop e)),mul_zero]

lemma inv_diff (ha : Hopf A) (h : x ∈ Invisible A) :
    differential A x ∈ Invisible A := by
  intro w hw
  induction w generalizing x with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j w =>
      simp only [List.mem_cons,not_or] at hw
      rw [differential, ih (x := fun l => x (i :: l))
        (fun v hv => h _ (by simp [hw.1,hv])) (by simp [hw.2.1,hw.2.2]),sub_zero]
      apply Finset.sum_eq_zero
      intro a _
      by_cases e : a = A.e
      · rw [e,prod_unit ha _ _ (.inl (Ne.symm hw.1)),zero_mul]
      rw [h _ (by simp [Ne.symm e,hw.2.2]),mul_zero]

lemma pure_mem (h : Pure G r n x) : x ∈ E G r n :=
  (le_sup_right : _ ≤ E G r n) (Submodule.subset_span h)

lemma inv_le (G : Generator A U V) (r n : ℕ) : Invisible A ≤ E G r n := le_sup_left

lemma E_ind {P : Co p I → Prop} (h : x ∈ E G r n)
    (inv : ∀ x, x ∈ Invisible A → P x)
    (pure : ∀ x, Pure G r n x → P x)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ c : ZMod p, ∀ x, P x → P (c • x)) : P x := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  apply add _ _ (inv a ha)
  clear h
  induction hb using Submodule.span_induction with
  | mem x hx => exact pure _ hx
  | zero => exact inv _ (Invisible A).zero_mem
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x _ hx => exact smul c x hx

lemma E_mono (G : Generator A U V) : Monotone (E G) := by
  intro i j hij n
  apply sup_le (inv_le G j n)
  apply Submodule.span_le.mpr
  intro x hx
  change Pure G i n x at hx
  apply pure_mem
  cases hx with
  | nil => exact .nil _
  | cons hb hj ht hx => exact .cons hb hj (ht.trans hij) hx

lemma prepend_mem {b : I → ZMod p} (hb : b ∈ U) (hj : j < G.h) (ht : j+t ≤ r)
    (hx : x ∈ E G t n) :
    prepend A (prod A b (power A G.a j)) x ∈ E G r (n+1) := by
  refine E_ind (P := fun z => prepend A (prod A b (power A G.a j)) z ∈ E G r (n+1)) hx ?_ ?_ ?_ ?_
  · intro x h
    apply inv_le
    rintro (_|⟨i,w⟩) hw
    · rfl
    simp [prepend,h w (fun e => hw (List.mem_cons_of_mem _ e))]
  · intro x h; exact pure_mem (.cons hb hj ht h)
  · intro x y hx hy
    convert (E G r (n+1)).add_mem hx hy using 1
    funext w; cases w <;> simp [prepend,mul_add]
  · intro c x hx
    convert (E G r (n+1)).smul_mem c hx using 1
    funext w; cases w <;> simp [prepend,mul_left_comm]

lemma raw_mul (hx : x ∈ E G r s) (hy : y ∈ E G j t) :
    cup s x y ∈ E G (r+j) (s+t) := by
  refine E_ind (P := fun z => cup s z y ∈ E G (r+j) (s+t)) hx ?_ ?_ ?_ ?_
  · intro x h; exact inv_le _ _ _ (inv_cup_left h _ _)
  · intro x h
    clear hx
    induction h with
    | nil r =>
      simpa [show cup 0 emptyWord y = y by funext w; simp [cup,emptyWord]] using
        (E_mono G (Nat.le_add_left j r) t hy)
    | @cons r n i u x b hb hi ht hx ih =>
      rw [Nat.succ_add]
      convert prepend_mem hb hi (show i+(u+j) ≤ r+j by omega) ih using 1
      funext w; cases w <;> simp [cup,prepend,mul_assoc]; rfl

  · intro x z hx hz
    convert (E G _ _).add_mem hx hz using 1
    funext w; simp [cup,add_mul]
  · intro c x hx
    convert (E G _ _).smul_mem c hx using 1
    funext w; simp [cup,mul_assoc]

variable {W : SpaceLetter p I}

lemma prepend_forms (hw : Coordinates A W) {b : I → ZMod p} (hb : b ∈ W)
    (hx : x ∈ Forms A W n) : prepend A b x ∈ Forms A W (n+1) := by
  constructor
  · rintro (_|⟨i,u⟩) v hu hv
    · convert W.smul_mem (x v) (W.sub_mem hb (W.smul_mem (b A.e) hw.unit)) using 1
      funext k; by_cases e : k = A.e <;> simp [strip,prepend,pick,e,mul_comm]
    · convert W.smul_mem (strip A b i) (hx.1 u v (fun e => hu (List.mem_cons_of_mem _ e)) hv) using 1
      funext k; by_cases e : k = A.e <;> simp [strip,prepend,e]
  · rintro (_|⟨i,w⟩) hn h
    · exact (h rfl).elim
    rw [List.length_cons,hx.2 w (fun e => hn (List.mem_cons_of_mem _ e))
      (right_ne_zero_of_mul (show strip A b i * x w ≠ 0 from h))]

lemma E_sub (hw : Coordinates A W)
    (hm : ∀ j ≤ r, j < G.h → ∀ b ∈ U, prod A b (power A G.a j) ∈ W) :
    E G r ≤ Forms A W := by
  intro n
  apply sup_le (Invisible_Forms A W n)
  apply Submodule.span_le.mpr
  intro x hx
  change Pure G r n x at hx
  induction hx with
  | nil =>
    constructor
    · intro u v _ _
      convert W.zero_mem using 1
      funext i; cases u <;> simp [strip,emptyWord]
    · rintro (_|⟨i,w⟩) _ h
      · rfl
      exact (h rfl).elim
  | cons hb hj ht hx ih =>
    exact prepend_forms hw (hm _ (by omega) hj _ hb) (ih fun j h => hm j (by omega))

lemma projection [Fact p.Prime] (W : SpaceLetter p I) :
    ∃ b : I → I → ZMod p, (∀ i, b i ∈ W) ∧
      ∀ f ∈ W, ∀ i, (∑ j, b j i * f j) = f i := by
  obtain ⟨g,hg⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let P := W.subtype.comp g
  refine ⟨fun i => P (pick i),fun i => (g (pick i)).property,?_⟩
  intro f hf i
  have h : P f = f := congrArg Subtype.val (DFunLike.congr_fun hg (⟨f,hf⟩ : W))
  have e : (∑ j, f j • pick j) = f := by funext k; simp [sum_apply,pick]
  have he := congrFun ((congrArg P e).trans h) i
  simpa [map_sum,sum_apply,mul_comm] using he

lemma of_agree {M : Space p I} (hi : Invisible A ≤ M) (hy : y ∈ M)
    (h : ∀ w, A.e ∉ w → x w = y w) : x ∈ M := by
  have e : x-y ∈ Invisible A := fun w hw => sub_eq_zero.mpr (h w hw)
  simpa using M.add_mem (hi e) hy

lemma Forms_sub [Fact p.Prime] (G : Generator A U V) (W : SpaceLetter p I) (c : ℕ)
    (h : ∀ b ∈ W, ∀ t n x, x ∈ E G t n → prepend A b x ∈ E G (c+t) (n+1))
    (n : ℕ) : Forms A W n ≤ E G (c*n) n := by
  induction n with
  | zero =>
    intro x hx
    apply of_agree (inv_le _ _ _) ((E G _ _).smul_mem (x []) (pure_mem (.nil _)))
    rintro (_|⟨i,w⟩) hw
    · simp [emptyWord]
    simp [emptyWord]
    by_contra e
    simpa using hx.2 _ hw e
  | succ n ih =>
    intro x hx
    obtain ⟨b,hb,he⟩ := projection W
    let y (i : I) (w : List I) := strip A (fun j => x (j :: w)) i
    have hy (i : I) : y i ∈ Forms A W n := by
      by_cases e : i = A.e
      · convert (Forms A W n).zero_mem using 1
        funext; simp [y,strip,e]
      constructor
      · intro u v hu hv
        simpa [y,strip,e] using hx.1 (i :: u) v (by simp [Ne.symm e,hu]) hv
      · intro w hw hn
        have a := hx.2 (i :: w) (by simp [Ne.symm e,hw]) (by simpa [y,strip,e] using hn)
        simpa using a
    rw [Nat.mul_succ, Nat.add_comm]
    apply of_agree (inv_le _ _ _) ((E G _ _).sum_mem (t := univ)
      (fun i _ => h _ (hb i) _ _ _ (ih (hy i))))
    rintro (_|⟨i,w⟩) hw
    · simp [sum_apply,prepend]
      by_contra e
      simpa using hx.2 [] hw e
    have hi : i ≠ A.e := fun e => hw (by simp [e])
    simpa [sum_apply,prepend,y,strip,hi] using
      (he _ (hx.1 [] w (by simp) (fun e => hw (List.mem_cons_of_mem _ e))) i).symm

section
variable (ha : Hopf A) (ex : Extension A U V) (G : Generator A U V)
include ha
lemma height_ge (hp : p.Prime) : 2 ≤ G.h := by
  rw [G.height]; split
  · exact le_rfl
  · exact hp.two_le

lemma E_base [hp : Fact p.Prime] (ex : Extension A U V) : E G 0 = Forms A U := by
  apply le_antisymm
  · apply E_sub ex.small
    intro j hj _ b hb
    rw [Nat.eq_zero_of_le_zero hj,power,rp ha]
    exact hb
  intro n
  simpa using Forms_sub G U 0 (by
    intro b hb t m x hx
    have h := prepend_mem hb (show 0 < G.h by have := height_ge ha G hp.out; omega)
      (le_refl (0+t)) hx
    rwa [power,rp ha] at h) n

lemma E_large (ex : Extension A U V) (r : ℕ) : E G r ≤ Forms A V :=
  E_sub ex.large fun j _ _ _b hb => ex.large.mul _ _ (ex.lt.le hb) (pwMem ex.large G.mem j)

omit ha in
lemma E_full [Fact p.Prime] (n : ℕ) : Forms A V n ≤ E G (G.h*n) n := by
  apply Forms_sub
  intro b hb t m x hx
  obtain ⟨c,he,_⟩ := G.basis b hb
  rw [← he]
  convert (E G (G.h+t) (m+1)).sum_mem (t := univ) (fun i : Fin G.h => fun _ =>
    prepend_mem (c i).property i.isLt (show i.val+t ≤ G.h+t from Nat.add_le_add i.isLt.le le_rfl) hx) using 1
  funext w
  cases w with
  | nil => simp [prepend,sum_apply]
  | cons i w =>
    by_cases e : i = A.e <;> simp [sum_apply,prepend,strip,e,sum_mul]; rfl
end

abbrev Arr (p : ℕ) (I : Type) := I → I → ZMod p
def outer (b c : I → ZMod p) : Arr p I := fun i j => b i * c j
def delta (A : Tables p I) (b : I → ZMod p) : Arr p I := fun i => shiftL A i b

def MonoLetter (G : Generator A U V) (k : ℕ) (f : I → ZMod p) :=
  ∃ b ∈ U, f = prod A b (power A G.a k)

def pairs (G : Generator A U V) (r : ℕ) : Submodule (ZMod p) (Arr p I) :=
  Submodule.span (ZMod p) {z | ∃ k l f g, k+l ≤ r ∧ MonoLetter G k f ∧
    MonoLetter G l g ∧ z = outer f g}

variable {a b c f g : I → ZMod p} {k : ℕ}

lemma pair_mem (hf : MonoLetter G k f) (hg : MonoLetter G j g) (hle : k+j ≤ r) :
    outer f g ∈ pairs G r := Submodule.subset_span ⟨k,j,f,g,hle,hf,hg,rfl⟩

lemma outer_span [Fact p.Prime] (z : Arr p I)
    (hr : ∀ i, z i ∈ U) (hc' : ∀ j, (fun i => z i j) ∈ U)
    (M : Submodule (ZMod p) (Arr p I))
    (h : ∀ b ∈ U, ∀ c ∈ U, outer b c ∈ M) : z ∈ M := by
  obtain ⟨b,hb,he⟩ := projection U
  convert M.sum_mem (t := univ) (fun i _ => h _ (hb i) _ (hr i)) using 1
  funext i j
  simpa [sum_apply,outer] using (he _ (hc' j) i).symm

section
variable (ha : Hopf A) (hu : Coordinates A U)
include ha
lemma mono_zero (G : Generator A U V) (hb : b ∈ U) : MonoLetter G 0 b :=
  ⟨b,hb,by rw [power,rp ha]⟩

lemma mono_next (hf : MonoLetter G k f) : MonoLetter G (k+1) (prod A f G.a) := by
  obtain ⟨b,hb,rfl⟩ := hf
  exact ⟨b,hb,pa ha _ _ _⟩

include hu
lemma mono_right (hf : MonoLetter G k f) (hb : b ∈ U) : MonoLetter G k (prod A f b) := by
  obtain ⟨c,hc',rfl⟩ := hf
  rw [pa ha,swap ha (hpw ha G.homogeneous k),← pa ha]
  exact ⟨_,hu.mul _ _ hc' (twMem ha hu _ hb),rfl⟩

lemma mono_twist (hf : MonoLetter G k f) (n : ℕ) : MonoLetter G k (twist A n f) := by
  obtain ⟨b,hb,rfl⟩ := hf
  refine ⟨_,U.smul_mem ((-1 : ZMod p)^((k*G.D)*n)) (twMem ha hu n hb),?_⟩
  funext i
  simp only [twist,prod_apply,mul_sum,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  by_cases e : power A G.a k l = 0
  · simp [e]
  by_cases t : A.d i j l = 0
  · simp [t]
  rw [← ha.cop_deg i j l t,hpw ha G.homogeneous k l e,Nat.add_mul,pow_add]
  ring
end

def crossPair (A : Tables p I) :
    Arr p I →ₗ[ZMod p] Arr p I →ₗ[ZMod p] Arr p I where
  toFun z :=
    { toFun := fun w i j =>
        ∑ x, ∑ y, ∑ u, ∑ v, A.d i x y * A.d j u v * (-1)^(A.deg y * A.deg u) *
          z x u * w y v
      map_add' := by intros; funext; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; funext; simp [mul_sum,mul_left_comm] }
  map_add' := by intros; ext; simp [mul_add,add_mul,sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum,mul_left_comm,mul_assoc]

lemma cross_outer (h : Homogeneous A n b) :
    crossPair A (outer f g) (outer b c) =
    outer (prod A f b) (prod A (twist A n g) c) := by
  funext i j
  conv_rhs => unfold outer; rw [mul_comm]
  simp only [crossPair,LinearMap.coe_mk,AddHom.coe_mk,outer,prod_apply,twist,mul_sum,sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases e : b y = 0
  · simp [e]
  rw [h y e,Nat.mul_comm n]
  ring

lemma delta_prod (ha : Hopf A) :
    delta A (prod A f g) = crossPair A (delta A f) (delta A g) := by
  funext i j
  exact expand ha _ _ _ _

section
variable [Fact p.Prime] (ha : Hopf A) (hu : Coordinates A U) (G : Generator A U V)
include ha hu

lemma delta_base (hb : b ∈ U) : delta A b ∈ pairs G 0 := by
  apply outer_span (U := U) _ (fun i => hu.left i _ hb) (fun j => hu.right j _ hb)
  exact fun _ hf _ hg => pair_mem (mono_zero ha G hf) (mono_zero ha G hg) le_rfl

lemma delta_gen (M : Submodule (ZMod p) (Arr p I))
    (h : ∀ b ∈ U, ∀ c ∈ U, outer b c ∈ M)
    (hl : outer G.a (pick A.e) ∈ M) (hr : outer (pick A.e) G.a ∈ M) :
    delta A G.a ∈ M := by
  let z := delta A G.a - outer G.a (pick A.e) - outer (pick A.e) G.a
  have e : G.a A.e = 0 := by
    by_contra hn
    exact G.pos.ne' ((G.homogeneous _ hn).symm.trans (de ha))
  have hz : z ∈ M := by
    refine outer_span z ?_ ?_ M h
    · intro i
      by_cases hi : i = A.e
      · convert U.zero_mem using 1
        funext j; simp [z,delta,outer,hi,e,pick,shiftL,ha.left]
      convert U.sub_mem (G.left i hi) (U.smul_mem (G.a i) hu.unit) using 1
      funext j; simp [z,delta,outer,pick,hi]
    · intro j
      by_cases hj : j = A.e
      · convert U.zero_mem using 1
        funext i; simp [z,delta,outer,hj,e,pick,shiftL,ha.right]
      convert U.sub_mem (G.right j hj) (U.smul_mem (G.a j) hu.unit) using 1
      funext i; simp [z,delta,outer,pick,hj,shiftL,shiftR,mul_comm]
  simpa [z] using M.add_mem (M.add_mem hz hr) hl

lemma cross_gen {z : Arr p I} (hz : z ∈ pairs G r) :
    crossPair A z (delta A G.a) ∈ pairs G (r+1) := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hx
  | mem z hz =>
    obtain ⟨k,l,f,g,hkl,hf,hg,rfl⟩ := hz
    let M := (pairs G (r+1)).comap (crossPair A (outer f g))
    apply delta_gen ha hu G M
    · intro b hb c hc'
      have e : outer b c = ∑ n ∈ univ.image A.deg, outer (component A n b) c := by
        conv_lhs => rw [splitDeg ha b]
        funext i j; simp [outer,sum_apply,sum_mul]
      rw [e]
      apply M.sum_mem; intro n _
      rw [Submodule.mem_comap,cross_outer (hc b n)]
      exact pair_mem (mono_right ha hu hf (hu.graded _ _ hb))
        (mono_right ha hu (mono_twist ha hu hg n) hc') (by omega)
    · rw [Submodule.mem_comap,cross_outer G.homogeneous,rp ha]
      exact pair_mem (mono_next ha hf) (mono_twist ha hu hg _) (by omega)
    · have hh : Homogeneous A 0 (pick A.e) := by
        intro i hi
        by_cases e : i = A.e
        · rw [e,de ha]
        simp [pick,e] at hi
      rw [Submodule.mem_comap,cross_outer hh,rp ha,
        show twist A 0 g = g by funext i; simp [twist]]
      exact pair_mem hf (mono_next ha hg) (by omega)

lemma delta_monomial (hb : b ∈ U) (j : ℕ) :
    delta A (prod A b (power A G.a j)) ∈ pairs G j := by
  induction j with
  | zero => rw [power,rp ha]; exact delta_base ha hu G hb
  | succ j ih =>
    change delta A (prod A b (prod A (power A G.a j) G.a)) ∈ _
    rw [← pa ha,delta_prod ha]
    exact cross_gen ha hu G ih
end

def prefixPair (A : Tables p I) (x : Co p I) (z : Arr p I) : Co p I
  | i :: j :: w => if i = A.e ∨ j = A.e then 0 else z i j * x w
  | _ => 0

lemma pair_prepend {z : Arr p I} (hz : z ∈ pairs G j) (hj : j < G.h)
    (ht : j+t ≤ r) (hx : x ∈ E G t n) : prefixPair A x z ∈ E G r (n+1+1) := by
  induction hz using Submodule.span_induction with
  | zero =>
    convert (E G r (n+1+1)).zero_mem using 1
    funext w; match w with
    | [] | [_] | _::_::_ => simp [prefixPair]
  | add a b _ _ ha hb =>
    convert (E G r (n+1+1)).add_mem ha hb using 1
    funext w; match w with
    | [] | [_] => simp [prefixPair]
    | i::j::w => simp only [prefixPair,Pi.add_apply]; split <;> simp [add_mul]
  | smul c a _ ha =>
    convert (E G r (n+1+1)).smul_mem c ha using 1
    funext w; match w with
    | [] | [_] => simp [prefixPair]
    | i::j::w => simp only [prefixPair,Pi.smul_apply]; split <;> simp [mul_assoc]
  | mem a ha =>
    obtain ⟨k,l,f,g,hkl,⟨b,hb,rfl⟩,⟨c,hc',rfl⟩,rfl⟩ := ha
    convert prepend_mem hb (show k < G.h by omega) (show k+(l+t) ≤ r by omega)
      (prepend_mem hc' (show l < G.h by omega) le_rfl hx) using 1
    funext w; match w with
    | [] | [_] => simp [prefixPair,prepend]
    | i::j::w =>
      by_cases hi : i = A.e <;> by_cases hj : j = A.e <;>
        simp [prefixPair,prepend,outer,strip,hi,hj,mul_assoc]

lemma diff_prefix (ha : Hopf A) (f : I → ZMod p) (x : Co p I) (w : List I)
    (hn : A.e ∉ w) :
    differential A (prepend A f x) w =
      (prefixPair A x (delta A f) - prepend A f (differential A x)) w := by
  match w with
  | [] | [_] => simp [differential,prefixPair,prepend]
  | i::j::w =>
    simp only [List.mem_cons,not_or] at hn
    have hi := Ne.symm hn.1
    have hj := Ne.symm hn.2.1
    rw [differential,Pi.sub_apply,prefixPair,ite_eq_right (not_or.mpr ⟨hi,hj⟩),prepend]
    simp only [prepend,differential_scalar,delta,shiftL,sum_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    by_cases h : k = A.e
    · simp [h,prod_unit ha i j (.inl hi)]
    simp [strip,h,mul_assoc]

lemma raw_diff [Fact p.Prime] (ha : Hopf A) (hu : Coordinates A U)
    (hx : x ∈ E G r n) : differential A x ∈ E G r (n+1) := by
  refine E_ind (P := fun z => diffEnd A z ∈ E G r (n+1)) hx ?_ ?_ ?_ ?_
  · exact fun _ h => inv_le _ _ _ (inv_diff ha h)
  · intro z hz
    clear hx
    change differential A z ∈ _
    induction hz with
    | nil r =>
      convert (E G r 1).zero_mem using 1
      funext w
      match w with
      | [] | [_] => rfl
      | i::j::w =>
        rw [differential]
        have e : (fun l => emptyWord (p := p) (i :: l)) = 0 := rfl
        rw [e,show differential A 0 = 0 from map_zero (diffEnd A)]
        simp [emptyWord]
    | @cons r n j t z b hb hj ht hz ih =>
      exact of_agree (inv_le _ _ _) ((E G _ _).sub_mem
        (pair_prepend (delta_monomial ha hu G hb j) hj ht (pure_mem hz))
        (prepend_mem hb hj ht ih)) (diff_prefix ha _ _)
  · intro a b ha hb
    rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a ha
    rw [map_smul]; exact Submodule.smul_mem _ _ ha

lemma ord_add (h : 2 ≤ G.h) (i j : ℕ) : ord G i + ord G j ≤ ord G (i+j) := by
  unfold ord
  by_cases e : (i+j)/2 = i/2 + j/2
  · rw [e,Nat.mul_add]; omega
  rw [show (i+j)/2 = i/2 + j/2 + 1 by omega,Nat.mul_succ,Nat.mul_add]
  omega

lemma ord_mono (h : 2 ≤ G.h) : Monotone (ord G) := by
  intro i j hij
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  exact (Nat.le_add_right _ _).trans (ord_add h i k)

theorem coverFiltration :
    ∀ (p : ℕ), Nat.Prime p → ∀ (I : Type) [Fintype I] [DecidableEq I]
      (A : Tables p I), Hopf A → ∀ U V, Extension A U V → ∀ G : Generator A U V,
        Algebra A (Forms A U) ∧ Algebra A (Forms A V) ∧ Filtration G := by
  intro p hp I _ _ A ha U V ex G
  let : Fact p.Prime := ⟨hp⟩
  have base := E_base ha G ex
  have large := E_large ha G ex
  have h := height_ge ha G hp
  refine ⟨⟨Invisible_Forms A U,fun _ _ hx => hx.2,?_,?_⟩,
    ⟨Invisible_Forms A V,fun _ _ hx => hx.2,?_,?_⟩,
    ⟨?_,fun _ => rfl,?_,?_,?_,?_,?_,E_mono G,
      fun _ _ _ hx => raw_diff ha ex.small hx,fun _ _ _ _ _ _ hx hy => raw_mul hx hy⟩⟩
  · rw [← base]
    exact fun _ _ hx => raw_diff ha ex.small hx
  · rw [← base]
    exact fun _ _ _ _ hx hy => raw_mul (G := G) (r := 0) (j := 0) hx hy
  · exact fun n _ hx => large (G.h*n) (n+1) (raw_diff ha ex.small (E_full G n hx))
  · exact fun s t _ _ hx hy => large (G.h*s+G.h*t) (s+t) (raw_mul (E_full G s hx) (E_full G t hy))
  · simpa [F,ord] using base
  · intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j => exact fun n => inv_le _ _ _
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact E_mono G (ord_mono h (Nat.le_of_succ_le_succ hij))
  · rintro (_|i)
    · exact Invisible_Forms A V
    exact large _
  · intro n x hx
    refine ⟨2*n+1,?_⟩
    simpa [F,ord] using E_full G n hx
  · rintro (_|i) n x hx
    · exact inv_diff ha hx
    exact raw_diff ha ex.small (show x ∈ E G (ord G i) n from hx)
  · intro i j s t x y hx hy
    exact E_mono G (ord_add h i j) (s+t) (raw_mul (G := G) (r := ord G i) (j := ord G j) hx hy)

end IndexGeometry.TOP05.HopfSeries
