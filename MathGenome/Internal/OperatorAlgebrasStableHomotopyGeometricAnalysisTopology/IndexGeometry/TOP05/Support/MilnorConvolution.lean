import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorConvolution
import Mathlib.RingTheory.PowerSeries.Expand

noncomputable section
namespace IndexGeometry.TOP05.MilnorConvolution
open UniversalHomologySpec MilnorSpec MilnorConvolutionSpec
open Finset.HasAntidiagonal
variable {p : ℕ}
set_option maxHeartbeats 800000

def D (i : ℕ) (f : Fn p) : Fn p := fun w => f (takePower i w)
def B (f : Fn p) : Fn p := fun w => f (0::w)
def twist (f : Fn p) : Fn p := fun w => (-1)^weight p w * f w

@[simp] lemma D0 (f : Fn p) : D 0 f = f := by ext; simp [D,takePower]
@[simp] lemma Dz (i : ℕ) : D i (0 : Fn p) = 0 := rfl
@[simp] lemma tz : twist (0 : Fn p) = 0 := by ext; simp [twist]

lemma cz (w : Word) : splitSum p w (fun _ _ => 0) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => cases i <;> simp [splitSum,ih]

@[simp] lemma left0 (g : Fn p) : convolution p 0 g = 0 := by
  ext w; simp [convolution,cz]
@[simp] lemma right0 (f : Fn p) : convolution p f 0 = 0 := by
  ext w; simp [convolution,cz]

lemma DC (i : ℕ) (f g : Fn p) : D i (convolution p f g) =
    ∑ t ∈ antidiagonal i, convolution p (D t.1 f) (D t.2 g) := by
  cases i with
  | zero => simp
  | succ i =>
    funext w
    simp only [Finset.sum_apply,D,convolution,takePower,Nat.succ_ne_zero,ite_false,splitSum]

lemma BC (f g : Fn p) : B (convolution p f g) =
    if p = 2 then 0 else convolution p (B f) g + convolution p (twist f) (B g) := by
  funext w
  by_cases h : p = 2 <;> simp [B,convolution,splitSum,h,twist,mul_assoc]

lemma single {f g : Fn p} {a b n : ℕ} (e : a+b=n)
    (hz : ∀ i j, i+j=n → i ≠ a → D i f = 0 ∨ D j g = 0) :
    D n (convolution p f g) = convolution p (D a f) (D b g) := by
  rw [DC,Finset.sum_eq_single_of_mem (a,b) (mem_antidiagonal.mpr e)]
  rintro ⟨i,j⟩ h ne
  change (i,j) ≠ (a,b) at ne
  have he : i+j=n := mem_antidiagonal.mp h
  rcases hz i j he (by intro hi; apply ne; exact Prod.ext hi (by dsimp; omega)) with h|h <;>
    simp [h]

abbrev U (p : ℕ) := delta p []
lemma DU {i : ℕ} (hi : 0 < i) : D i (U p) = 0 := by
  funext w; simp [U,D,takePower,hi.ne',delta]
@[simp] lemma BU : B (U p) = 0 := by funext w; simp [B,U,delta]
@[simp] lemma tU : twist (U p) = U p := by
  funext w; cases w <;> simp [twist,U,delta,weight]

def Clean (f : Fn p) := ∀ w, 0 ∈ w → f w = 0

lemma cleanD {f : Fn p} (h : Clean f) (i : ℕ) : Clean (D i f) := by
  intro w hw; apply h; unfold takePower; split <;> simp [hw]

lemma cleanC {f g : Fn p} (hf : Clean f) (hg : Clean g) : Clean (convolution p f g) := by
  intro w
  induction w generalizing f g with
  | nil => simp
  | cons i w ih =>
    cases i with
    | zero =>
      intro _
      have a : B f = 0 := funext fun w => hf _ (by simp)
      have b : B g = 0 := funext fun w => hg _ (by simp)
      change B (convolution p f g) w = _
      rw [BC,a,b]; simp
    | succ i =>
      intro hw
      change D (i+1) (convolution p f g) w = _
      rw [DC,Finset.sum_apply]
      exact Finset.sum_eq_zero fun t _ => ih (cleanD hf _) (cleanD hg _) (by simpa using hw)

lemma unitC (f : Fn p) (hf : p = 2 → Clean f) (w : Word) :
    convolution p (U p) f w = f w ∧ convolution p f (U p) w = f w := by
  induction w generalizing f with
  | nil => simp [convolution,splitSum,U,delta]
  | cons i w ih =>
    cases i with
    | zero =>
      change B (convolution p (U p) f) w = B f w ∧ B (convolution p f (U p)) w = B f w
      rw [BC,BC]
      by_cases h : p = 2
      · simp [h, B, hf h _ (show 0 ∈ 0::w by simp)]
      · simpa [h] using ih (B f) (fun h2 => (h h2).elim)
    | succ i =>
      change D (i+1) (convolution p (U p) f) w = D (i+1) f w ∧
        D (i+1) (convolution p f (U p)) w = D (i+1) f w
      rw [single (Nat.zero_add _) (fun a b _ ha => .inl (DU (by omega))),
          single (Nat.add_zero _) (fun a b e ha => .inr (DU (by omega))),D0]
      exact ih _ (fun h => cleanD (hf h) _)

lemma wt (p i : ℕ) (a : Word) : weight p (takePower i a) =
    (if p = 2 then i else 2*i*(p-1)) + weight p a := by
  cases i <;> simp [takePower,weight,shift]

lemma homogeneous (w : Word) (h : Word → Word → ZMod p)
    (hz : ∀ a b, weight p a + weight p b = weight p w → h a b = 0) :
    splitSum p w h = 0 := by
  induction w generalizing h with
  | nil => exact hz [] [] rfl
  | cons i w ih =>
    cases i with
    | zero =>
      rw [splitSum]; split
      · rfl
      rw [ih _ (fun a b e => hz _ _ (by rw [weight,weight,add_assoc,e])),
          ih _ (fun a b e => mul_eq_zero_of_right _ (hz _ _ (by rw [weight,weight]; omega))),
          add_zero]
    | succ i =>
      rw [splitSum]
      apply Finset.sum_eq_zero
      rintro ⟨i,j⟩ hj
      have e : i+j=_ := mem_antidiagonal.mp hj
      apply ih; intro a b hab; apply hz
      dsimp
      rw [wt,wt,weight,shift,ite_eq_right (Nat.succ_ne_zero _)];
        split_ifs <;> rw [← e,← hab] <;> ring

theorem closure : MilnorConvolutionSpec.closure := by
  intro p _ d e f g hf hg
  have c {d : ℕ} {f : Fn p} (h : Supported p d f) (h2 : p = 2) : Clean f := by
    intro w hw; by_contra ne; exact (h w ne).2 h2 hw
  refine ⟨?_,funext fun w => (unitC f (c hf) w).1,funext fun w => (unitC f (c hf) w).2⟩
  intro w hw
  refine ⟨?_,fun h2 h => hw (cleanC (c hf h2) (c hg h2) _ h)⟩
  by_contra h
  apply hw
  apply homogeneous
  intro a b hab
  by_cases ha : f a = 0
  · simp [ha]
  by_cases hb : g b = 0
  · simp [hb]
  exact (h (hab.symm.trans (congrArg₂ (·+·) (hf a ha).1 (hg b hb).1))).elim

lemma cleanDelta {w : Word} (h : 0 ∉ w) : Clean (delta p w) := by
  intro v hv; exact ite_eq_right (by rintro rfl; contradiction)

lemma noZero (hp : p.Prime) (k : ℕ) : 0 ∉ tower p k := by
  induction k with
  | zero => simp [tower]
  | succ k ih => simp [tower,ih,Ne.symm (pow_ne_zero k hp.ne_zero)]

lemma fixed {f : Fn p} (hf : Clean f) : twist f = f := by
  funext w
  by_cases h : 0 ∈ w
  · simp [twist,hf w h]
  by_cases h2 : p = 2
  · subst p; simp [twist,show (-1 : ZMod 2) = 1 by decide]
  suffices (-1 : ZMod p)^weight p w = 1 by simp [twist,this]
  induction w with
  | nil => simp [weight]
  | cons i w ih =>
    simp only [List.mem_cons,not_or] at h
    rw [weight,shift,ite_eq_right h2,ite_eq_right (Ne.symm h.1),pow_add,ih h.2,pow_mul,pow_mul]
    simp

structure Peak (f : Fn p) (n : ℕ) (g : Fn p) : Prop where
  top : D n f = g
  above : ∀ i, n < i → D i f = 0
  beta : B f = 0

lemma Peak.mul {f g u v : Fn p} {a b : ℕ} (h : Peak f a u) (k : Peak g b v) :
    Peak (convolution p f g) (a+b) (convolution p u v) where
  top := by
    rw [single (show a+b=a+b from rfl) (fun i j e ne => by
      by_cases hi : a < i
      · exact Or.inl (h.above i hi)
      · exact Or.inr (k.above j (by omega))),h.top,k.top]
  above n hn := by
    rw [DC]
    apply Finset.sum_eq_zero
    intro t ht
    have e := mem_antidiagonal.mp ht
    by_cases hi : a < t.1
    · rw [h.above _ hi,left0]
    · rw [k.above _ (by omega),right0]
  beta := by rw [BC,h.beta,k.beta]; simp

lemma peakU : Peak (U p) 0 (U p) := ⟨D0 _,fun _ h => DU h,BU⟩

lemma peakD {i : ℕ} (hi : i ≠ 0) (w : Word) :
    Peak (delta p (i::w)) i (delta p w) where
  top := by funext v; simp [D,takePower,hi,delta]
  above j hj := by funext v; simp [D,takePower,show j ≠ 0 by omega,delta,hj.ne']
  beta := by funext v; simp [B,delta,Ne.symm hi]

abbrev X (p : ℕ) (i : ℕ) := delta p (tower p i)
abbrev T (p : ℕ) (i : ℕ) := delta p (tower p i ++ [0])

lemma px (hp : p.Prime) (i : ℕ) : Peak (X p (i+1)) (p^i) (X p i) :=
  peakD (pow_ne_zero _ hp.ne_zero) _
lemma ptau (hp : p.Prime) (i : ℕ) : Peak (T p (i+1)) (p^i) (T p i) :=
  peakD (pow_ne_zero _ hp.ne_zero) _

lemma peakList {f : ℕ → Fn p} (h : ∀ i, Peak (f (i+1)) (p^i) (f i)) (l : List ℕ) :
    Peak (prod p f (l.map Nat.succ)) (l.map (p^·)).sum (prod p f l) := by
  induction l with
  | nil => exact peakU
  | cons i l ih => exact (h i).mul ih

lemma cleanX (hp : p.Prime) (l : List ℕ) : Clean (prod p (X p) l) := by
  induction l with
  | nil => exact cleanDelta (by simp)
  | cons i l ih => exact cleanC (cleanDelta (noZero hp i)) ih

lemma extra (hp : p.Prime) (n : ℕ) (l : List ℕ) :
    Peak (prod p (X p) (List.replicate n 1 ++ l.map Nat.succ))
      (n + (l.map (p^·)).sum) (prod p (X p) l) := by
  induction n with
  | zero => simpa using peakList (px hp) l
  | succ n ih =>
    have e : convolution p (X p 0) (prod p (X p) l) = prod p (X p) l :=
      funext fun w => (unitC _ (fun _ => cleanX hp l) w).1
    have h := (px hp 0).mul ih
    rw [e,pow_zero] at h
    rw [List.replicate_succ,List.cons_append,show n+1+(l.map (p^·)).sum =
      1+(n+(l.map (p^·)).sum) by omega]
    exact h

def need (p : ℕ) : Word → ℕ
  | [] => 0
  | 0::w => p*w.headD 0 + 1
  | (i+1)::_ => p*(i+1)

lemma followsNeed (p i : ℕ) (w : Word) : follows p i w ↔ need p w ≤ i := by
  rcases w with _|⟨_|j,w⟩ <;> simp [follows,need]

lemma raiseMass (p : ℕ) (l : List ℕ) :
    ((l.map Nat.succ).map (p^·)).sum = p * (l.map (p^·)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,pow_succ',mul_add]

lemma totalMass {w : Word} (h : admissible p w) : mass p (indices p w) = need p w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [admissible] at h
    specialize ih h.2
    cases i with
    | zero =>
      have hw : w.headD 1 ≠ 0 := (show p ≠ 2 ∧ w.headD 1 ≠ 0 by simpa using h.1).2
      have e : need p w = p*w.headD 0 := by
        rcases w with _|⟨_|j,w⟩ <;> simp_all [need]
      rw [indices,need,← e,← ih]
      simp [mass]; omega
    | succ i =>
      have hi : need p w ≤ i+1 := (followsNeed _ _ _).mp (by simpa using h.1)
      rw [indices,need]
      simp only [mass,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
        smul_eq_mul,pow_one,raiseMass]
      unfold mass at ih
      rw [mul_comm (_ - _) p,add_assoc,← mul_add,← mul_add,ih,Nat.sub_add_cancel hi]

lemma stepPeak (hp : p.Prime) {i : ℕ} {w : Word} (h : admissible p ((i+1)::w)) :
    Peak (test p (indices p ((i+1)::w))) (i+1) (test p (indices p w)) := by
  rw [admissible] at h
  have hi : mass p (indices p w) ≤ i+1 := by
    rw [totalMass h.2,followsNeed p (i+1) w |>.symm]; simpa using h.1
  let l := indices p w
  have a := (extra hp (i+1-mass p l) l.1).mul (peakList (ptau hp) l.2)
  rw [add_assoc,show (l.1.map (p^·)).sum + (l.2.map (p^·)).sum = mass p l from rfl,
    Nat.sub_add_cancel hi] at a
  exact a

lemma betaStep (hp : p.Prime) {w : Word} (h : admissible p (0::w)) :
    B (test p (indices p (0::w))) = test p (indices p w) := by
  simp only [admissible,ite_true] at h
  have h2 := h.1.1
  have ht : B (prod p (T p) (indices p w).2) = 0 := by
    rcases w with _|⟨_|j,w⟩
    · exact BU
    · exact (h.1.2 rfl).elim
    · exact (peakList (ptau hp) (indices p w).2).beta
  let x := prod p (X p) (indices p w).1
  let t := prod p (T p) (indices p w).2
  have cx : Clean x := cleanX hp _
  have bx : B x = 0 := funext fun w => cx _ (by simp)
  have u : convolution p (U p) t = t :=
    funext fun w => (unitC t (fun e => (h2 e).elim) w).1
  change B t = 0 at ht
  change B (convolution p x (convolution p (T p 0) t)) = convolution p x t
  rw [BC,BC,ite_eq_right h2,ite_eq_right h2,bx,fixed cx,ht,right0,add_zero,left0,zero_add,
    show B (T p 0) = U p by funext v; simp [B,T,tower,U,delta],u]

lemma base : test p (indices p []) = U p :=
  funext fun w => (unitC (U p) (fun _ => cleanDelta (by simp)) w).1

theorem triangular : MilnorConvolutionSpec.triangular := by
  intro p hp w hw
  let : Fact p.Prime := ⟨hp⟩
  induction w with
  | nil =>
    rw [base]
    refine ⟨by simp [U,delta],fun z _ _ hz => ?_⟩
    exact ite_eq_right (by rintro rfl; exact lt_irrefl _ hz)
  | cons i w ih =>
    have ha := hw
    rw [admissible] at ha
    specialize ih ha.2
    have e (v : Word) : test p (indices p (i::w)) (i::v) = test p (indices p w) v := by
      cases i with
      | zero => exact congrFun (betaStep hp hw) v
      | succ i => exact congrFun (stepPeak hp hw).top v
    rw [e]
    refine ⟨ih.1,?_⟩
    rintro (_|⟨j,z⟩) hz hwt hlt
    · simp [key] at hlt
    by_cases eq : i = j
    · subst j
      rw [e]
      exact ih.2 z (by rw [admissible] at hz; exact hz.2)
        (by simpa [weight] using hwt) (by simpa [key] using hlt)
    simp only [key,List.map_cons,List.cons_lt_cons_iff] at hlt
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j =>
        simp only [ite_true,Nat.succ_ne_zero,ite_false,not_top_lt,false_or] at hlt
        exact (WithTop.top_ne_coe hlt.1).elim
    | succ i =>
      cases j with
      | zero => exact congrFun (stepPeak hp hw).beta z
      | succ j =>
        simp only [Nat.succ_ne_zero,ite_false] at hlt
        have lt : i+1 < j+1 := WithTop.coe_lt_coe.mp
          (hlt.resolve_right (fun h => eq (WithTop.coe_eq_coe.mp h.1)))
        exact congrFun ((stepPeak hp hw).above (j+1) lt) z

open PowerSeries (coeff)
variable {R : Type} [CommRing R]

def liftSeries (E : Fn p →+ R) : Fn p →+ PowerSeries R where
  toFun f := PowerSeries.mk fun n => E (D n f)
  map_zero' := by apply PowerSeries.ext; intro n; simp
  map_add' f g := by
    apply PowerSeries.ext; intro n
    simp only [map_add,PowerSeries.coeff_mk,show ∀ n, D n (f+g) = D n f + D n g from fun _ => rfl]

lemma coeffLift (E : Fn p →+ R) (f : Fn p) (n : ℕ) :
    coeff n (liftSeries E f) = E (D n f) := PowerSeries.coeff_mk n (fun j => E (D j f))

lemma mulLift {E : Fn p →+ R} (h : ∀ f g, E (convolution p f g) = E f * E g)
    (f g : Fn p) : liftSeries E (convolution p f g) = liftSeries E f * liftSeries E g := by
  apply PowerSeries.ext; intro n
  simp only [PowerSeries.coeff_mul,coeffLift,DC,map_sum,h]

lemma unitLift {E : Fn p →+ R} (h : E (U p) = 1) : liftSeries E (U p) = 1 := by
  apply PowerSeries.ext; intro n
  rw [coeffLift,PowerSeries.coeff_one]
  cases n with
  | zero => simpa
  | succ n => simp [DU (Nat.succ_pos _)]

lemma Ddelta {n : ℕ} (hn : n ≠ 0) (v : Word) :
    D n (delta p v) = if v.head? = some n then delta p v.tail else 0 := by
  funext w
  cases v with
  | nil => simp [D,takePower,hn,delta]
  | cons a v =>
    by_cases e : a = n
    · simp [D,takePower,hn,delta,e]
    · simp [D,takePower,hn,delta,e,Ne.symm e]

lemma scaleLift [Fact p.Prime] [CharP R p] {E : Fn p →+ R} {i : ℕ}
    (h : ∀ v : Word, E (delta p (v.map (p^i * ·))) = E (delta p v) ^ p^i)
    (v : Word) :
    liftSeries E (delta p (v.map (p^i * ·))) = liftSeries E (delta p v) ^ p^i := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hq := pow_ne_zero i hp
  rw [← PowerSeries.map_iterateFrobenius_expand p hp]
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map,coeffLift]
  by_cases hd : p^i ∣ n
  · obtain ⟨m,rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul,coeffLift,iterateFrobenius_def]
    by_cases hm : m = 0
    · simpa [hm] using h v
    rw [Ddelta (mul_ne_zero hq hm),Ddelta hm]
    cases v with
    | nil => simp [zero_pow hq]
    | cons a v =>
      by_cases e : a = m
      · simpa [e] using h v
      · simp [mul_right_inj' hq,e,zero_pow hq]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hd,map_zero,Ddelta
      (show n ≠ 0 from fun e => hd (e.symm ▸ dvd_zero _))]
    have ne : (v.map (p^i * ·)).head? ≠ some n := by
      cases v with
      | nil => simp
      | cons a v => simpa using (show p^i*a ≠ n from fun e => hd ⟨a,e.symm⟩)
    rw [ite_eq_right ne,map_zero]

/-- One series variable per slot. Index zero in a slot omits that power. -/
lemma detector [Fact p.Prime] (i : ℕ) (w : Word) (hw : 0 ∉ w) :
    ∃ (A : Type) (_ : CommRing A) (_ : CharP A p) (E : Fn p →+ A),
      E (U p) = 1 ∧ (∀ f g, E (convolution p f g) = E f * E g) ∧
      (∀ v : Word, E (delta p (v.map (p^i * ·))) = E (delta p v) ^ p^i) ∧
      ∀ f g, E f = E g → f w = g w := by
  induction w with
  | nil =>
    let E : Fn p →+ ZMod p :=
      { toFun := fun f => f []
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨ZMod p,inferInstance,inferInstance,E,by simp [E,U,delta],
      fun f g => rfl,?_,fun _ _ h => h⟩
    intro v
    cases v <;> simp [E,delta]
  | cons a w ih =>
    simp only [List.mem_cons,not_or] at hw
    obtain ⟨A,r,c,E,u,m,s,d⟩ := ih hw.2
    refine ⟨PowerSeries A,inferInstance,charP_of_injective_ringHom
      (PowerSeries.C_injective (R := A)) p,liftSeries E,unitLift u,mulLift m,scaleLift s,?_⟩
    intro f g h
    have e := congrArg (coeff a) h
    rw [coeffLift,coeffLift] at e
    simpa [D,takePower,Ne.symm hw.1] using d _ _ e

theorem frobeniusTower : MilnorConvolutionSpec.frobeniusTower := by
  intro p hp k i
  let : Fact p.Prime := ⟨hp⟩
  funext w
  by_cases hw : 0 ∈ w
  · have c (n : ℕ) : Clean (power p (X p k) n) := by
      induction n with
      | zero => exact cleanDelta (by simp)
      | succ n ih => exact cleanC ih (cleanDelta (noZero hp k))
    have z : 0 ∉ (tower p k).map (p^i * ·) := by
      intro h
      obtain ⟨a,ha,e⟩ := List.mem_map.mp h
      exact mul_ne_zero (pow_ne_zero i hp.ne_zero) (show a ≠ 0 by
        rintro rfl; exact noZero hp k ha) e
    exact (c _ _ hw).trans (cleanDelta z w hw).symm
  obtain ⟨A,r,c,E,u,m,s,d⟩ := detector (p := p) i w hw
  apply d
  rw [s]
  generalize p^i = n
  induction n with
  | zero => rw [MilnorConvolutionSpec.power,pow_zero]; exact u
  | succ n ih => rw [MilnorConvolutionSpec.power,m,ih,pow_succ]

end IndexGeometry.TOP05.MilnorConvolution
