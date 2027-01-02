import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfShuffleData
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfCoverFiltration

noncomputable section
namespace IndexGeometry.TOP05.HopfSeries.Columns
open HopfRestrictionSpec Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
variable {p : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (A : Tables p I) {U V : SpaceLetter p I}

variable {A}
variable {G : Generator A U V} {i j s t n : ℕ} {x y z : Co p I}
namespace Vertical
variable (h : ℕ)
@[simp] lemma valid_cons (a : ℕ) (w : List ℕ) :
    Valid h (a::w) ↔ (0 < a ∧ a < h) ∧ Valid h w := by simp [Valid]

end Vertical

open Vertical
def expandPowers (G : Generator A U V) : (Fin G.h → U) →ₗ[ZMod p] (I → ZMod p) where
  toFun b := ∑ k, prod A (b k).val (power A G.a k.val)
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [smul_sum]

lemma readers [Fact p.Prime] (ex : Extension A U V) (G : Generator A U V) : ∃ L, Reads G L := by
  classical
  have hinj : Function.Injective (expandPowers G) := by
    intro b c he
    have hm : expandPowers G b ∈ V := by
      change (∑ k, prod A (b k).val (power A G.a k.val)) ∈ V
      apply V.sum_mem
      intro k _
      have hb : (b k).val ∈ V := by
        exact ex.lt.le (b k).property
      exact ex.large.mul _ _ hb (pwMem ex.large G.mem _)
    exact (G.basis _ hm).unique rfl he.symm
  obtain ⟨g,hg⟩ := (expandPowers G).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let L (j : ℕ) : (I → ZMod p) →ₗ[ZMod p] ZMod p :=
    if hj : j < G.h then
      { toFun := fun f => (j.factorial : ZMod p) * (g f ⟨j,hj⟩).val A.e
        map_add' := by intros; simp [mul_add]
        map_smul' := by intros; simp [mul_left_comm] }
    else 0
  refine ⟨L,?_⟩
  intro j _ hj k hk b hb
  let c : Fin G.h → U := fun i => if i.val = k then ⟨b,hb⟩ else 0
  have e : expandPowers G c = prod A b (power A G.a k) := by
    change (∑ i : Fin G.h, prod A (c i).val (power A G.a i.val)) = _
    rw [sum_eq_single (⟨k,hk⟩ : Fin G.h)]
    · simp [c]
    · intro i _ hi
      have h : i.val ≠ k := fun e => hi (Fin.ext e)
      simp [c,h]
    · simp
  have eg : g (expandPowers G c) = c := DFunLike.congr_fun hg c
  change L j (prod A b (power A G.a k)) = _
  rw [← e]
  by_cases h : j = k <;> simp [L,hj,hk,eg,c,h]

variable {L : Readers p I}

lemma read_mul (L : Readers p I) (v w : List ℕ) (x y : Co p I) :
    readWord L (v++w) (cup v.length x y) = readWord L v x * readWord L w y := by
  induction v generalizing x with
  | nil =>
    change readWord L w (x [] • y) = x [] * readWord L w y
    exact map_smul _ _ _
  | cons a v ih =>
    change L a (fun i => readWord L (v++w) (cup v.length (fun u => x (i::u)) y)) =
      L a (fun i => readWord L v (fun u => x (i::u))) * readWord L w y
    rw [mul_comm,← smul_eq_mul,← map_smul]
    congr 1
    funext i
    rw [ih, mul_comm]
    rfl


lemma Reads.apply (hL : Reads G L) (j : ℕ) (hj : 0 < j) (hj' : j < G.h)
    (k : ℕ) (hk : k < G.h) (b) (hb : b ∈ U) :
    L j (prod A b (power A G.a k)) = if j = k then (j.factorial : ZMod p) * b A.e else 0 :=
  hL j hj hj' k hk b hb

lemma Reads.base (hL : Reads G L) (ha : Hopf A) (hj : 0 < j) (hj' : j < G.h)
    {b} (hb : b ∈ U) : L j b = 0 := by
  have h := hL.apply j hj hj' 0 (by omega) b hb
  simpa [power,rp ha,hj.ne'] using h

lemma Reads.strip_eq (hL : Reads G L) (ha : Hopf A) (ex : Extension A U V)
    (hj : 0 < j) (hj' : j < G.h) (b) : L j (strip A b) = L j b := by
  have he : strip A b = b - b A.e • pick A.e := by
    funext i; by_cases hi : i = A.e <;> simp [strip,pick,hi]
  rw [he,map_sub,map_smul,hL.base ha hj hj' ex.small.unit,smul_zero,sub_zero]

lemma read_prepend (hL : Reads G L) (ha : Hopf A) (ex : Extension A U V)
    (hj : 0 < j) (hj' : j < G.h) (b) (w : List ℕ) (x : Co p I) :
    readWord L (j::w) (prepend A b x) = L j b * readWord L w x := by
  change L j (fun i => readWord L w (strip A b i • x)) = _
  rw [← hL.strip_eq ha ex hj hj' b, mul_comm,← smul_eq_mul,← map_smul]
  congr 1
  funext i
  rw [map_smul]
  exact mul_comm _ _

variable (ha : Hopf A) (ex : Extension A U V) (hL : Reads G L)
include ha ex hL

lemma read_inv {w} (hw : Valid G.h w) (hx : x ∈ Invisible A) :
    readWord L w x = 0 := by
  induction w generalizing x with
  | nil => exact hx [] (by simp)
  | cons a w ih =>
    rw [valid_cons] at hw
    change L a (fun i => readWord L w (fun u => x (i::u))) = 0
    rw [← hL.strip_eq ha ex hw.1.1 hw.1.2]
    convert (L a).map_zero using 2
    funext i
    by_cases hi : i = A.e
    · simp [strip,hi]
    rw [strip,ite_eq_right hi]
    exact ih hw.2 (fun u hu => hx _ (by simp [Ne.symm hi,hu]))

lemma read_lower {r w} (hw : Valid G.h w) (hr : r < w.sum) (hx : x ∈ E G r n) :
    readWord L w x = 0 := by
  refine E_ind (P := fun y => readWord L w y = 0) hx
    (fun _ h => read_inv ha ex hL hw h) ?_ ?_ ?_
  · intro y hy
    clear hx
    induction hy generalizing w with
    | nil =>
      cases w with
      | nil => simp at hr
      | cons a w =>
        change L a (fun i => readWord L w (0 : Co p I)) = 0
        simp
        exact map_zero _
    | @cons r n j t x b hb hj ht hx ih =>
      cases w with
      | nil => simp at hr
      | cons a w =>
        rw [valid_cons] at hw
        erw [read_prepend hL ha ex hw.1.1 hw.1.2, hL a hw.1.1 hw.1.2 j hj b hb]
        rw [List.sum_cons] at hr
        split
        · rw [ih hw.2 (by omega),mul_zero]
        · rw [zero_mul]
  · intros; simp_all only [map_add,add_zero]
  · intros; simp_all only [map_smul,smul_zero]

lemma read_power (hj : 0 < j) (hj' : j < G.h) (hk : i < G.h) :
    L j (power A G.a i) = if j = i then (j.factorial : ZMod p) else 0 := by
  simpa [lp ha,pick] using hL.apply j hj hj' i hk _ ex.small.unit

omit ha ex hL

lemma pull_apply (L : Readers p I) (a : ℕ) (f : Co p I) (u : List I) :
    pull L a f u = L a (fun i => f (i::u)) := by
  have e : (fun i => f (i::u)) = ∑ j, f (j::u) • pick j := by
    funext i; simp [pick,sum_apply]
  rw [e,map_sum]
  simp [pull,LinearMap.sum_apply,sum_apply,slice,mul_comm]

lemma read_pull (L : Readers p I) (a : ℕ) (v : List ℕ) (f : Co p I) :
    readWord L v (pull L a f) = readWord L (a::v) f := by
  let g := fun i => readWord L v (slice i f)
  have e : g = ∑ j, g j • pick j := by funext i; simp [pick,sum_apply]
  change _ = L a g
  conv_rhs => rw [e,map_sum]
  simp [pull,LinearMap.sum_apply,map_sum,g,mul_comm]

lemma shuffle_cons (G : Generator A U V) (L : Readers p I) a v i u f :
    shuffle G L (a::v) (i::u) f =
      signV G a (i::u) * shuffle G L v (i::u) (pull L a f) +
      (-1)^(a::v).length * shuffle G L (a::v) u (slice i f) := by
  rw [shuffle]; rfl

lemma shuffle_nil (G : Generator A U V) (L : Readers p I) v f :
    shuffle G L v [] f = readWord L v f := by
  cases v <;> rw [shuffle]; rfl

include ha ex hL

omit ha ex hL in
lemma slice_base {a : I} (hi : a ≠ A.e) (hx : x ∈ Forms A U (s+1)) :
    slice a x ∈ Forms A U s := by
  constructor
  · intro u v hu hv
    exact hx.1 (a::u) v (by simp [Ne.symm hi,hu]) hv
  · intro w hw hn
    exact Nat.succ.inj (hx.2 (a::w) (by simp [Ne.symm hi,hw]) hn)

lemma pull_base {a} (ha' : 0 < a ∧ a < G.h) (hx : x ∈ Forms A U (s+1)) (y : Co p I) :
    pull L a (cup (s+1) x y) ∈ Invisible A := by
  intro u hu
  rw [pull_apply]
  have e : (fun i => cup (s+1) x y (i::u)) =
      y (u.drop s) • (fun i => x (i::u.take s)) := by funext i; simp [cup,mul_comm]
  erw [e,map_smul,← hL.strip_eq ha ex ha'.1 ha'.2, hL.base ha ha'.1 ha'.2
    (hx.1 [] (u.take s) (by simp) (fun h => hu (List.mem_of_mem_take h))),smul_zero]

lemma pull_inv {a} (ha' : 0 < a ∧ a < G.h) (hx : x ∈ Invisible A) :
    pull L a x ∈ Invisible A := by
  intro u hu
  rw [pull_apply,← hL.strip_eq ha ex ha'.1 ha'.2]
  convert (L a).map_zero using 2
  funext i; by_cases e : i = A.e
  · simp [strip,e]
  simp [strip,e,hx _ (by simp [Ne.symm e,hu] : A.e ∉ i::u)]

lemma shuffle_inv {x : Co p I} {v u} (hv : Valid G.h v) (hu : A.e ∉ u) (hx : x ∈ Invisible A) :
    shuffle G L v u x = 0 := by
  match v,u with
  | [],u => rw [shuffle]; exact hx u hu
  | a::v,[] => rw [shuffle_nil]; exact read_inv ha ex hL hv hx
  | a::v,i::u =>
    have h := (valid_cons _ _ _).mp hv
    simp only [List.mem_cons,not_or] at hu
    rw [shuffle_cons,shuffle_inv h.2 (by simp [hu.1,hu.2] : A.e ∉ i::u) (pull_inv ha ex hL h.1 hx),
        shuffle_inv hv hu.2 (show slice i x ∈ Invisible A from
          fun w hw => hx _ (by simp [hu.1,hw] : A.e ∉ i::w))]
    simp
termination_by v.length + u.length
decreasing_by all_goals simp

omit ha ex hL
def tint (G : Generator A U V) (a : ℕ) (x : Co p I) : Co p I :=
  fun u => signV G a u * x u

lemma tint_mem (ha : Hopf A) (ex : Extension A U V) (a : ℕ) (hx : x ∈ Forms A U n) :
    tint G a x ∈ Forms A U n := by
  refine ⟨?_,fun w hw hn => hx.2 w hw (right_ne_zero_of_mul hn)⟩
  intro u v hu hv
  convert U.smul_mem (signV G a (u++v)) (twMem ha ex.small (G.D*a) (hx.1 u v hu hv)) using 1
  funext i
  by_cases e : i = A.e
  · simp [strip,e,twist]
  simp only [strip,e,ite_false,tint,signV,Pi.smul_apply,smul_eq_mul,twist,
    List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.mul_add,pow_add]
  rw [Nat.mul_comm (A.deg i)]
  ring

lemma pull_prepend (L : Readers p I) (a) (b : I → ZMod p) (x : Co p I) :
    pull L a (prepend A b x) = L a (strip A b) • x := by
  funext u
  rw [pull_apply]
  have e : (fun i => prepend A b x (i::u)) = x u • strip A b := by
    funext i; simp [prepend,mul_comm]
  rw [e,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

lemma image_prepend (G : Generator A U V) (L : Readers p I) (a v b x) :
    imageWord G L (a::v) (prepend A b x) =
      L a (strip A b) • tint G a (imageWord G L v x) +
      ((-1 : ZMod p)^(a::v).length) • prepend A b (imageWord G L (a::v) x) := by
  funext u
  change shuffle G L (a::v) u _ = _
  cases u with
  | nil =>
    rw [shuffle_nil,← read_pull,pull_prepend,map_smul,← shuffle_nil G]
    simp [tint,signV,prepend,imageWord,shuffle_nil]
  | cons i u =>
    rw [shuffle_cons,pull_prepend,map_smul,
      show slice i (prepend A b x) = strip A b i • x from rfl,map_smul]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,tint,prepend]
    change _ = _ * (_ * shuffle G L v (i::u) x) + _ * (_ * shuffle G L (a::v) u x)
    ring

def output (A : Tables p I) (U : SpaceLetter p I) (r n : ℕ) (v : List ℕ) : Space p I :=
  if r < v.sum ∨ n < v.length then Invisible A else Forms A U (n-v.length)

lemma output_inv (A : Tables p I) (U : SpaceLetter p I) (r n v) :
    Invisible A ≤ output A U r n v := by
  unfold output; split
  · exact le_rfl
  · exact Invisible_Forms _ _ _

include ha ex hL

lemma image_pure {r} (hx : Pure G r n x) (v) (hv : Valid G.h v) (hr : r ≤ v.sum) :
    imageWord G L v x ∈ output A U r n v := by
  induction hx generalizing v with
  | nil r =>
    cases v with
    | nil =>
      have he : imageWord G L [] emptyWord = emptyWord := by
        funext u; change shuffle G L [] u _ = _; rw [shuffle]; rfl
      rw [he]
      have er : r = 0 := by simpa using hr
      subst r
      simp [output]
      exact E_sub ex.small (fun j hj hj' b hb => by
        have : j = 0 := by omega
        subst j; simpa [power,rp ha]) _ (pure_mem (Pure.nil 0 : Pure G 0 0 emptyWord))
    | cons a v =>
      apply output_inv
      intro u hu
      change shuffle G L (a::v) u emptyWord = 0
      match u with
      | [] =>
        rw [shuffle_nil,← read_pull]
        have h : pull L a emptyWord = 0 := by
          funext w; rw [pull_apply]; exact map_zero _
        rw [h,map_zero]
      | i::u =>
        rw [shuffle_cons,show pull L a emptyWord = 0 from by
          funext w; rw [pull_apply]; exact map_zero _,show slice i emptyWord = 0 from rfl]
        simp
  | @cons r n j t x b hb hj ht hx ih =>
    cases v with
    | nil =>
      have hj0 : j = 0 := by simp at hr; omega
      subst j
      have e : dualProduct A b (power A G.a 0) = b := rp ha b
      rw [e]
      have h := ih [] hv (by simp at hr ⊢; omega)
      simp [output] at h ⊢
      have he : imageWord G L [] = LinearMap.id := by
        ext f u; change shuffle G L [] u _ = _; rw [shuffle]; rfl
      rw [he,LinearMap.id_apply] at h ⊢
      exact prepend_forms ex.small hb h
    | cons a v =>
      have hv' := (valid_cons _ _ _).mp hv
      rw [image_prepend,hL.strip_eq ha ex hv'.1.1 hv'.1.2]
      change L a (prod A b (power A G.a j)) • _ + _ ∈ _
      rw [hL.apply a hv'.1.1 hv'.1.2 j hj b hb]
      apply Submodule.add_mem
      · split
        · rename_i e; subst a
          apply Submodule.smul_mem
          rw [List.sum_cons] at hr
          have h := ih v hv'.2 (by omega)
          unfold output at h ⊢
          simp only [List.sum_cons,List.length_cons,Nat.succ_sub_succ_eq_sub]
          split at h
          · suffices hInv : tint G j (imageWord G L v x) ∈ Invisible A by
              split
              · exact hInv
              · exact Invisible_Forms _ _ _ hInv
            intro u hu
            simp [tint,h _ hu]
          · rw [ite_eq_right (by omega)]
            exact tint_mem ha ex _ h
        · rw [zero_smul]; exact Submodule.zero_mem _
      · apply Submodule.smul_mem
        have h := ih (a::v) hv (by omega)
        unfold output at h
        split at h
        · apply output_inv
          rintro (_|⟨i,u⟩) hu
          · rfl
          simp [prepend,h _ (fun e => hu (List.mem_cons_of_mem _ e) : A.e ∉ u)]
        · have hj0 : j = 0 := by omega
          subst j
          rw [show dualProduct A b (power A G.a 0) = b from rp ha b,output,ite_eq_right (by omega),
            show n+1-(a::v).length = n-(a::v).length+1 by omega]
          exact prepend_forms ex.small hb h

lemma image_mem {r v} (hx : x ∈ E G r n) (hv : Valid G.h v) (hr : r ≤ v.sum) :
    imageWord G L v x ∈ output A U r n v := by
  refine E_ind (P := fun x => imageWord G L v x ∈ output A U r n v) hx ?_ ?_ ?_ ?_
  · exact fun _ h => output_inv _ _ _ _ _ (fun _ hu => shuffle_inv ha ex hL hv hu h)
  · exact fun _ h => image_pure ha ex hL h v hv hr
  · intro a b h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  · intro a b h; rw [map_smul]; exact Submodule.smul_mem _ _ h

lemma image_under {r v} (hx : x ∈ E G r n) (hv : Valid G.h v) (hr : r < v.sum) :
    imageWord G L v x ∈ Invisible A := by
  have h := image_mem ha ex hL hx hv hr.le
  simpa [output,hr] using h

omit ha ex hL
def X (G : Generator A U V) : Module.End (ZMod p) (Arr p I) :=
  (crossPair A).flip (outer G.a (pick A.e))

def Y (G : Generator A U V) : Module.End (ZMod p) (Arr p I) :=
  (crossPair A).flip (outer (pick A.e) G.a)

def raisePair (G : Generator A U V) := X G + Y G

def residue (G : Generator A U V) :=
  delta A G.a - outer G.a (pick A.e) - outer (pick A.e) G.a

variable (ha : Hopf A)
include ha

lemma X_outer (G : Generator A U V) (b c : I → ZMod p) :
    X G (outer b c) = outer (prod A b G.a) (twist A G.D c) := by
  rw [X,LinearMap.flip_apply]
  rw [cross_outer G.homogeneous,rp ha]

lemma Y_outer (G : Generator A U V) (b c : I → ZMod p) :
    Y G (outer b c) = outer b (prod A c G.a) := by
  have hh : Homogeneous A 0 (pick A.e) := by
    intro i hi
    by_cases e : i = A.e
    · rw [e,de ha]
    simp [pick,e] at hi
  rw [Y,LinearMap.flip_apply]
  rw [cross_outer hh,rp ha,show twist A 0 c = c by funext i; simp [twist]]

lemma commuteXY [Fact p.Prime] (hc : central p G.D) : Commute (X G) (Y G) := by
  change X G * Y G = Y G * X G
  apply LinearMap.ext
  intro z
  rw [← sub_eq_zero,← LinearMap.sub_apply,← LinearMap.mem_ker]
  apply outer_span (U := ⊤) z (fun _ => Submodule.mem_top) (fun _ => Submodule.mem_top)
  intro b _ c _
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,Module.End.mul_apply,Module.End.mul_apply,
    Y_outer ha,X_outer ha,X_outer ha,Y_outer ha,tw_prod ha G.homogeneous hc]

lemma leading_binomial [Fact p.Prime] {k} (hk : k < G.h) :
    raisePair G ^ k = ∑ m ∈ range (k+1),
      (k.choose m) • (Y G ^ (k-m) * X G ^ m) := by
  by_cases hc : central p G.D
  · rw [raisePair,Commute.add_pow (commuteXY ha hc)]
    apply sum_congr rfl
    intro i _
    rw [((commuteXY ha hc).pow_pow i (k-i)).eq, nsmul_eq_mul, Nat.cast_comm]
  have hh : G.h = 2 := by rw [G.height]; unfold central at hc; split <;> omega
  rw [hh] at hk
  interval_cases k <;> simp [raisePair,sum_range_succ,add_comm]

variable (ex : Extension A U V)
include ex

lemma residue_span [Fact p.Prime] (G : Generator A U V)
    (M : Submodule (ZMod p) (Arr p I))
    (h : ∀ b ∈ U, ∀ c ∈ U, outer b c ∈ M) : residue G ∈ M := by
  have e : G.a A.e = 0 := by
    by_contra hn
    exact G.pos.ne' ((G.homogeneous _ hn).symm.trans (de ha))
  apply outer_span (U := U) _ _ _ M h
  · intro i
    by_cases hi : i = A.e
    · convert U.zero_mem using 1
      funext j; simp [residue,delta,outer,hi,e,pick,shiftL,ha.left]
    convert U.sub_mem (G.left i hi) (U.smul_mem (G.a i) ex.small.unit) using 1
    funext j; simp [residue,delta,outer,pick,hi]
  · intro j
    by_cases hj : j = A.e
    · convert U.zero_mem using 1
      funext i; simp [residue,delta,outer,hj,e,pick,shiftL,ha.right]
    convert U.sub_mem (G.right j hj) (U.smul_mem (G.a j) ex.small.unit) using 1
    funext i; simp [residue,delta,outer,pick,hj,shiftL,shiftR,mul_comm]

lemma residue_preserves [Fact p.Prime] {r} {q : Arr p I} (hq : q ∈ pairs G r) :
    crossPair A q (residue G) ∈ pairs G r := by
  induction hq using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hx
  | mem z hz =>
    obtain ⟨k,l,f,g,hkl,hf,hg,rfl⟩ := hz
    let M := (pairs G r).comap (crossPair A (outer f g))
    apply residue_span ha ex G M
    intro b hb c hc'
    have e : outer b c = ∑ n ∈ univ.image A.deg, outer (component A n b) c := by
      conv_lhs => rw [splitDeg ha b]
      funext i j; simp [outer,sum_apply,sum_mul]
    rw [e]
    apply M.sum_mem; intro n _
    rw [Submodule.mem_comap,cross_outer (hc b n)]
    exact pair_mem (mono_right ha ex.small hf (ex.small.graded _ _ hb))
      (mono_right ha ex.small (mono_twist ha ex.small hg n) hc') hkl

lemma raise_mem {r} {q : Arr p I} (hq : q ∈ pairs G r) :
    raisePair G q ∈ pairs G (r+1) := by
  induction hq using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem z hz =>
    obtain ⟨k,l,f,g,hkl,hf,hg,rfl⟩ := hz
    rw [raisePair,LinearMap.add_apply,X_outer ha,Y_outer ha]
    exact Submodule.add_mem _ (pair_mem (mono_next ha hf) (mono_twist ha ex.small hg _) (by omega))
      (pair_mem hf (mono_next ha hg) (by omega))

lemma leading_delta [Fact p.Prime] (G : Generator A U V)
    {b} (hb : b ∈ U) (j : ℕ) :
    delta A (prod A b (power A G.a (j+1))) - (raisePair G ^ (j+1)) (delta A b) ∈
      pairs G j := by
  induction j with
  | zero =>
    rw [pow_one,show power A G.a 1 = G.a from lp ha _,delta_prod ha]
    have h := residue_preserves ha ex (delta_base ha ex.small G hb)
    simp only [residue,map_sub] at h
    rw [raisePair,LinearMap.add_apply,← sub_sub]
    exact h
  | succ j ih =>
    have h := residue_preserves ha ex (delta_monomial ha ex.small G hb (j+1))
    have h' := raise_mem ha ex ih
    have e : prod A b (power A G.a (j+1+1)) =
        prod A (prod A b (power A G.a (j+1))) G.a := (pa ha _ _ _).symm
    rw [e,delta_prod ha,pow_succ',Module.End.mul_apply]
    rw [map_sub] at h'
    convert (pairs G (j+1)).add_mem h h' using 1
    simp only [residue,map_sub,raisePair,X,Y,LinearMap.add_apply,LinearMap.flip_apply]
    abel

omit ex in
lemma X_pow (G : Generator A U V) (b c : I → ZMod p) (k : ℕ) :
    (X G ^ k) (outer b c) = outer (prod A b (power A G.a k)) (twist A (G.D*k) c) := by
  induction k with
  | zero =>
    rw [pow_zero,Module.End.one_apply,power,rp ha,Nat.mul_zero,
      show twist A 0 c = c by funext i; simp [twist]]
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,X_outer ha,pa ha]
    have ht : twist A G.D (twist A (G.D*k) c) = twist A (G.D*(k+1)) c := by
      funext i
      simp only [twist,Nat.mul_succ,Nat.mul_add,pow_add]
      ring
    rw [ht]
    rfl

omit ex in
lemma Y_pow (G : Generator A U V) (b c : I → ZMod p) (k : ℕ) :
    (Y G ^ k) (outer b c) = outer b (prod A c (power A G.a k)) := by
  induction k with
  | zero => rw [pow_zero,Module.End.one_apply,power,rp ha]
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,Y_outer ha,pa ha]
    rfl

omit ex in
lemma leading_outer [Fact p.Prime] {k} (hk : k < G.h) (b c : I → ZMod p) :
    (raisePair G ^ k) (outer b c) =
      ∑ m ∈ range (k+1), (k.choose m) • outer
        (prod A b (power A G.a m))
        (prod A (twist A (G.D*m) c) (power A G.a (k-m))) := by
  rw [leading_binomial ha hk,LinearMap.sum_apply]
  apply sum_congr rfl
  intro m _
  rw [LinearMap.smul_apply,Module.End.mul_apply,X_pow ha,Y_pow ha]


omit ha ex

theorem shuffleReaders : readersSpec := by
  intro p hp I _ _ A _ U V ex G
  let _ : Fact p.Prime := ⟨hp⟩
  exact readers ex G

theorem shuffleLeading : leadingSpec := by
  intro p hp I _ _ A ha U V ex G
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨raisePair G, fun _ hb j => leading_delta ha ex G hb j,
    fun _ hk f g => leading_outer ha hk f g⟩

end IndexGeometry.TOP05.HopfSeries.Columns
