import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Transverse

noncomputable section
namespace FourVolumes.EQ01.D01_01
open Spatial.Spec Transverse.Spec Transverse Spec Filter Topology
open scoped ContDiff
variable {n N m : ℕ} {r : ℕ∞ω} {p : Space n} {q : Chart n}
  {g : Space n → ℝ} {s : Expr n N}

lemma raiseValid (hs : Valid r q m s) : Valid r q (m+1) s := by
  induction s with
  | src => exact hs
  | atom l w => simp only [Valid] at *; omega
  | add _ _ ih ik => exact ⟨ih hs.1, ik hs.2⟩
  | app _ _ ih => exact ⟨hs.1, ih hs.2⟩

lemma dtValid (hr : ∞ ≤ r) (hs : Valid r q m s) : Valid r q (m+1) (dt s) := by
  induction s with
  | src f => exact regD hr hs _
  | atom l w => simp only [dt, Valid] at *; omega
  | add _ _ ih ik => exact ⟨ih hs.1, ik hs.2⟩
  | app A t ih => exact ⟨⟨regD hr hs.1 _, raiseValid hs.2⟩,hs.1,ih hs.2⟩

lemma jetReg (hr : ∞ ≤ r) (hs : Valid r (p,0) m s) {d : Data n N}
    (hd : Regular r p m d) : Reg r p (atZero d s) := by
  induction s with
  | src f => exact regTr hs
  | atom l w =>
    change Reg r p (tang w (d l))
    have h := hd l hs.1
    clear hs
    induction w with
    | nil => exact h
    | cons i w ih => exact regD hr ih _
  | add _ _ ih ik => exact regAdd (ih hs.1) (ik hs.2)
  | app A t ih =>
    filter_upwards [regTr hs.1, ih hs.2] with x hx hy
    exact hx.clm_apply hy

lemma jetEq (hs : Valid r (p,0) m s) {d v : Data n N}
    (hd : Agree p m d v) : atZero d s =ᶠ[𝓝 p] atZero v s := by
  induction s with
  | src => exact EventuallyEq.rfl
  | atom l w =>
    change tang w (d l) =ᶠ[𝓝 p] tang w (v l)
    have h := hd l hs.1
    clear hs
    induction w with
    | nil => exact h
    | cons i w ih => exact eqD ih _
  | add _ _ ih ik => exact (ih hs.1).add (ik hs.2)
  | app A t ih =>
    filter_upwards [ih hs.2] with x hx
    simp only [atZero,hx]

def build (m : ℕ) (s : Expr n N) (d : Data n N) (j : ℕ) : Space n → Vec N :=
  if j < m then d j else
    atZero (fun l => if _h : l < j then build m s d l else 0) (dt^[j-m] s)
termination_by j

lemma iterValid (hr : ∞ ≤ r) (hs : Valid r q m s) (k : ℕ) :
    Valid r q (m+k) (dt^[k] s) := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply', ← Nat.add_assoc]; exact dtValid hr ih

lemma construct (hr : ∞ ≤ r) (hs : Valid r (p,0) m s) (d : Data n N)
    (hd : Regular r p m d) :
    ∃ v, Agree p m v d ∧ (∀ j, Reg r p (v j)) ∧ Formal p m s v := by
  refine ⟨build m s d, ?_, ?_, ?_⟩
  · intro j hj
    rw [build, ite_eq_left hj]
  · intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rw [build]
      split
      · exact hd j (by assumption)
      · apply jetReg hr (iterValid hr hs (j-m))
        intro l hl
        have h : l < j := by omega
        simp only [dite_eq_left h]
        exact ih l h
  · intro k
    rw [build, ite_eq_right (by omega : ¬ m+k < m), Nat.add_sub_cancel_left]
    apply jetEq (iterValid hr hs k)
    intro l hl
    simp [hl]

lemma unique (hr : ∞ ≤ r) (hs : Valid r (p,0) m s)
    (d v : Data n N) (h : Agree p m d v) (hd : Formal p m s d) (hv : Formal p m s v)
    (j : ℕ) : d j =ᶠ[𝓝 p] v j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < m
    · exact h j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    exact (hd k).trans ((jetEq (iterValid hr hs k) ih).trans (hv k).symm)

lemma charts (hg : Reg r p g) :
    Reg r (p,g p) (flat g) ∧ Reg r (p,0) (back g) := by
  constructor
  · filter_upwards [((continuousAt_fst (p := (p,g p))).tendsto.eventually hg)] with x hx
    exact contDiffAt_fst.prodMk (contDiffAt_snd.sub (hx.comp x contDiffAt_fst))
  · filter_upwards [((continuousAt_fst (p := (p,(0:ℝ)))).tendsto.eventually hg)] with x hx
    exact contDiffAt_fst.prodMk (contDiffAt_snd.add (hx.comp x contDiffAt_fst))

@[simp] lemma fb (g : Space n → ℝ) (y : Chart n) : flat g (back g y) = y := by
  simp [flat,back]
@[simp] lemma bf (g : Space n → ℝ) (y : Chart n) : back g (flat g y) = y := by
  simp [flat,back]

lemma pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Chart n → E} (hg : Reg r p g) (ha : Reg r (p,g p) A) :
    Reg r (p,0) (A ∘ back g) := by
  have hb := (charts hg).2
  have ht : Tendsto (back g) (𝓝 (p,0)) (𝓝 (p,g p)) := by
    simpa [back] using hb.self_of_nhds.continuousAt.tendsto
  filter_upwards [ht.eventually ha,hb] with x hx hy
  exact hx.comp x hy

def delta (i : Option (Fin n)) (j : Fin n) : Chart n → ℝ :=
  fun _ => if i = some j then 1 else 0

lemma nuReg (hr : ∞ ≤ r) (hg : Reg r p g) (i : Option (Fin n)) :
    Reg r (p,0) (nu g i) := by
  cases i with
  | none => exact Eventually.of_forall fun _ => contDiffAt_const
  | some i =>
    filter_upwards [((continuousAt_fst (p := (p,(0:ℝ)))).tendsto.eventually
      (regD hr hg (e i)))] with x hx
    exact (hx.comp x contDiffAt_fst).neg

lemma powerReg (hr : ∞ ≤ r) (hg : Reg r p g) (w : Word n) :
    Reg r (p,0) (power g w) := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => contDiffAt_const
  | cons i w ih => exact regMul (nuReg hr hg i) ih

lemma chain (hr : ∞ ≤ r) (hg : Reg r p g) (i : Option (Fin n))
    {u : Chart n → Vec N} (hu : Reg ∞ (p,0) u) :
    (D (axis i) (u ∘ flat g)) ∘ back g =ᶠ[𝓝 (p,0)] field (nu g i) (delta i) u := by
  filter_upwards [hu, (continuousAt_fst (p := (p,(0:ℝ)))).tendsto.eventually
    (smooth hr hg)] with x hx hy
  have hd := (hy.differentiableAt (by simp)).hasFDerivAt
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := back g x)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := back g x)
  have hf := hfst.prodMk (hsnd.sub (hd.comp (back g x) hfst))
  have hu' : DifferentiableAt ℝ u (flat g (back g x)) := by
    rw [fb]; exact hx.differentiableAt (by simp)
  have he := (hu'.hasFDerivAt.comp (back g x) hf).fderiv
  change fderiv ℝ (u ∘ flat g) (back g x) (axis i) = _
  rw [show fderiv ℝ (u ∘ flat g) (back g x) = _ from he]
  cases i with
  | none => simp [axis,field,nu,delta,T,D,back,flat,Finset.sum_apply]
  | some i =>
    simp [axis,field,nu,delta,X,T,D,back,flat,Finset.sum_apply,ite_smul]
    rw [← map_smul, ← map_neg (fderiv ℝ u x), ← map_add]
    congr 1
    ext <;> simp

lemma wordExpand (hr : ∞ ≤ r) (hg : Reg r p g) (w : Word n) :
    ∃ t, Good r (p,0) w.length t ∧ ∀ u : Chart n → Vec N, Reg ∞ (p,0) u →
      partials w (u ∘ flat g) ∘ back g =ᶠ[𝓝 (p,0)]
        power g w • (D (T n))^[w.length] u + ambient u t := by
  induction w with
  | nil =>
    refine ⟨.zero,trivial,fun u _ => ?_⟩
    simp [power,ambient,partials,Function.comp_def]
  | cons i w ih =>
    obtain ⟨s,hs,es⟩ := ih
    have hb := nuReg hr hg i
    have ha : ∀ j, Reg r (p,0) (delta i j) := fun _ => Eventually.of_forall fun _ => contDiffAt_const
    obtain ⟨t,ht,et⟩ := stepRow (N := N) hr hb ha hs
    obtain ⟨v,hv,ev⟩ := stepTerm (N := N) (j := w.length) hr hb ha
      (powerReg hr hg w) w.length [] (by simp)
    refine ⟨.add v t, ⟨hv,ht⟩, fun u hu => ?_⟩
    let U := power g w • (D (T n))^[w.length] u
    have hU : Reg ∞ (p,0) U :=
      regSmul (smooth hr (powerReg hr hg w)) (normReg hu _)
    have hV := ambientReg hr hs hu
    have tf : Tendsto (flat g) (𝓝 (p,g p)) (𝓝 (p,0)) := by
      simpa [flat] using (charts hg).1.self_of_nhds.continuousAt.tendsto
    have tb : Tendsto (back g) (𝓝 (p,0)) (𝓝 (p,g p)) := by
      simpa [back] using (charts hg).2.self_of_nhds.continuousAt.tendsto
    have h : partials w (u ∘ flat g) =ᶠ[𝓝 (p,g p)] (U + ambient u s) ∘ flat g := by
      simpa only [Function.comp_def,bf] using (es u hu).comp_tendsto tf
    simp only [List.length_cons, power, ambient, ← add_assoc]
    exact (((eqD h (axis i)).comp_tendsto tb).trans (chain hr hg i (regAdd hU hV))).trans
      ((fieldAdd hU hV _ _).trans ((ev u hu).add (et u hu)))

def liftRow : Row n → Expr n N
| .zero => .src 0
| .term c l w => .app (c • (1 : Chart n → Mat N)) (.atom l w)
| .add a b => .add (liftRow a) (liftRow b)

lemma liftValid {j : ℕ} {a : Row n} (ha : Good r q j a) (hj : j ≤ m) :
    Valid r q m (liftRow (N := N) a) := by
  induction a with
  | zero => exact Eventually.of_forall fun _ => contDiffAt_const
  | term c l w =>
    exact ⟨regSmul ha.1 (Eventually.of_forall fun _ => contDiffAt_const),
      ha.2.1.trans_le hj, ha.2.2.trans hj⟩
  | add a b ih ik => exact ⟨ih ha.1,ik ha.2⟩

lemma liftEval (u : Chart n → Vec N) (y : Chart n) (a : Row n) :
    eval u y (liftRow a) = ambient u a y := by
  induction a with
  | zero => rfl
  | term c l w => rfl
  | add a b ih ik => simp [liftRow,eval,ambient,ih,ik]

lemma systemExpand (hr : ∞ ≤ r) (hg : Reg r p g) {P : System n N}
    (hp : coeff r (p,g p) m P) :
    Reg r (p,0) (lead g m P) ∧ ∃ s : Expr n N, Valid r (p,0) m s ∧
    ∀ u : Chart n → Vec N, Reg ∞ (p,0) u → ∀ᶠ y in 𝓝 (p,0),
      act (u ∘ flat g) (back g y) P =
        lead g m P y ((D (T n))^[m] u y) + eval u y s := by
  induction P with
  | nil =>
    refine ⟨Eventually.of_forall fun _ => contDiffAt_const,.src 0,
      Eventually.of_forall fun _ => contDiffAt_const,fun u _ => ?_⟩
    simp [act,lead,eval]
  | cons z P ih =>
    obtain ⟨A,w⟩ := z
    obtain ⟨hl,s,hs,he⟩ := ih hp.2.2
    obtain ⟨t,ht,et⟩ := wordExpand (N := N) hr hg w
    have ha := pull hg hp.1
    have hw := hp.2.1
    have hv := liftValid (N := N) ht hw
    have hc := powerReg hr hg w
    rw [lead]
    by_cases h : w.length = m
    · rw [ite_eq_left h]
      refine ⟨regAdd (regSmul hc ha) hl,
        .add (.app (A ∘ back g) (liftRow t)) s, ⟨⟨ha,hv⟩,hs⟩,fun u hu => ?_⟩
      filter_upwards [et u hu,he u hu] with y hy hz
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply',h] at hy
      simp only [act,hy,hz,eval,liftEval,Function.comp_apply,Pi.add_apply,Pi.smul_apply',
        add_apply,smul_apply,map_add,map_smul]
      abel
    · rw [ite_eq_right h, zero_add]
      have hlt := lt_of_le_of_ne hw h
      refine ⟨hl,.add (.app (A ∘ back g)
        (.add (.app (power g w • (1 : Chart n → Mat N)) (.atom w.length [])) (liftRow t))) s,
        ⟨⟨ha,⟨⟨regSmul hc (Eventually.of_forall fun _ => contDiffAt_const),
          hlt,by simpa using hw⟩,hv⟩⟩,hs⟩,fun u hu => ?_⟩
      filter_upwards [et u hu,he u hu] with y hy hz
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply'] at hy
      simp only [act,hy,hz,eval,liftEval,Function.comp_apply,Pi.smul_apply',
        smul_apply,Pi.one_apply,one_apply_eq_self,List.foldr_nil]
      abel

lemma isolate {A : Mat N} (ha : IsUnit A) (u v f : Vec N) :
    A u + v = f ↔ u = Ring.inverse A (f + (-1 : Mat N) v) := by
  simp only [neg_apply,one_apply_eq_self,← sub_eq_add_neg]
  rw [← eq_sub_iff_add_eq]
  constructor
  · intro h
    rw [← h]
    change u = (Ring.inverse A * A) u
    rw [Ring.inverse_mul_cancel A ha]; rfl
  · intro h
    rw [h]
    change (A * Ring.inverse A) (f-v) = _
    rw [Ring.mul_inverse_cancel A ha]; rfl

theorem result : Result := by
  refine ⟨conversion,?_⟩
  intro n N m _ r hr p g P f hg hp hf hn
  obtain ⟨hl,s,hs,he⟩ := systemExpand hr hg hp
  have ho : ∀ᶠ y in 𝓝 (p,0), IsUnit (lead g m P y) :=
    hl.self_of_nhds.continuousAt.eventually (Units.isOpen.eventually_mem hn)
  have hi : Reg r (p,0) (fun y => Ring.inverse (lead g m P y)) := by
    filter_upwards [ho,hl] with y hy hz
    exact (contDiffAt_ringInverse ℝ hy.unit).comp y hz
  let t : Expr n N := .app (fun y => Ring.inverse (lead g m P y))
    (.add (.src (f ∘ back g)) (.app (fun _ => -1) s))
  have ht : Valid r (p,0) m t :=
    ⟨hi,pull hg hf,Eventually.of_forall fun _ => contDiffAt_const,hs⟩
  refine ⟨(charts hg).1,(charts hg).2,fun y => ⟨fb g y,bf g y⟩,hi,t,ht,?_,
    construct hr ht,unique hr ht,fun k => ?_⟩
  · intro u hu
    filter_upwards [he u hu,ho] with y hy hz
    rw [hy]
    exact isolate hz _ _ _
  · have hk := iterValid hr ht k
    exact ⟨hk,fun _ => jetReg hr hk,fun _ _ => jetEq hk⟩

/-- Evaluation of a normal-form expression on an actual field. -/
def value (u : Chart n → Vec N) (s : Expr n N) := fun y => eval u y s

variable {u : Chart n → Vec N}

lemma valueSmooth (hr : ∞ ≤ r) (hs : Valid r q m s) (hu : Reg ∞ q u) :
    Reg ∞ q (value u s) := by
  induction s with
  | src f => exact smooth hr hs
  | atom l w => exact horReg (normReg hu l) w
  | add a b ih ik => exact regAdd (ih hs.1) (ik hs.2)
  | app A a ih =>
    filter_upwards [smooth hr hs.1,ih hs.2] with y hy hz
    exact hy.clm_apply hz

lemma valueDt (hr : ∞ ≤ r) (hs : Valid r q m s) (hu : Reg ∞ q u) :
    D (T n) (value u s) =ᶠ[𝓝 q] value u (dt s) := by
  induction s with
  | src => exact EventuallyEq.rfl
  | atom l w =>
    change D (T n) (horizontal w ((D (T n))^[l] u)) =ᶠ[𝓝 q]
      horizontal w ((D (T n))^[l+1] u)
    rw [Function.iterate_succ_apply']
    exact commute (normReg hu l) w
  | add a b ih ik =>
    refine EventuallyEq.trans ?_ ((ih hs.1).add (ik hs.2))
    filter_upwards [valueSmooth hr hs.1 hu,valueSmooth hr hs.2 hu] with y hy hz
    have h := ((hy.differentiableAt (by simp)).hasFDerivAt.add
      (hz.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (value u a + value u b) y (T n) = _
    rw [h]
    rfl
  | app A a ih =>
    filter_upwards [smooth hr hs.1,valueSmooth hr hs.2 hu,ih hs.2] with y hy hz he
    have h := ((hy.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hz.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (fun z => A z (value u a z)) y (T n) = _
    rw [h]
    change A y (D (T n) (value u a) y) + D (T n) A y (value u a y) =
      D (T n) A y (value u a y) + A y (value u (dt a) y)
    rw [he,add_comm]

lemma valueTrace (hu : Reg ∞ (p,0) u) (s : Expr n N) :
    tr (value u s) =ᶠ[𝓝 p] atZero (normal u) s := by
  induction s with
  | src => exact EventuallyEq.rfl
  | atom l w => exact restrictHor (normReg hu l) w
  | add a b ih ik => exact ih.add ik
  | app A a ih =>
    filter_upwards [ih] with x hx
    exact congrArg (A (x,0)) hx

/-- Every smooth solution of the isolated equation has exactly the formal jet. -/
theorem formalOfSolution (hr : ∞ ≤ r) (hs : Valid r (p,0) m s) (hu : Reg ∞ (p,0) u)
    (he : (D (T n))^[m] u =ᶠ[𝓝 (p,0)] value u s) :
    Formal p m s (normal u) := by
  have h (k : ℕ) : (D (T n))^[m+k] u =ᶠ[𝓝 (p,0)] value u (dt^[k] s) := by
    induction k with
    | zero => exact he
    | succ k ih =>
      rw [← Nat.add_assoc,Function.iterate_succ_apply',Function.iterate_succ_apply' dt]
      exact (eqD ih _).trans (valueDt hr (iterValid hr hs k) hu)
  intro k
  exact ((h k).comp_tendsto (incl p)).trans (valueTrace hu _)


namespace ComplexJets
variable {n N m : ℕ} {r : ℕ∞ω} {p : Space n} {q : Chart n}
  {g : Space n → ℝ} {s : CExpr n N}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {L : CVec N →L[ℝ] Vec N} {u : E → CVec N} {v : E → Vec N}

/-- A smooth complex germ and its image under a fixed real projection. -/
structure Projects (L : CVec N →L[ℝ] Vec N) (x : E)
    (u : E → CVec N) (v : E → Vec N) : Prop where
  reg : Reg ∞ x u
  eq : L ∘ u =ᶠ[𝓝 x] v

lemma projReg (L : CVec N →L[ℝ] Vec N) (hu : Reg ∞ x u) : Reg ∞ x (L ∘ u) :=
  hu.mono fun y hy => L.contDiff.contDiffAt.comp y hy

lemma Projects.diff (h : Projects L x u v) (a : E) :
    Projects L x (D a u) (D a v) := by
  refine ⟨regD le_rfl h.reg a, EventuallyEq.trans ?_ (eqD h.eq a)⟩
  filter_upwards [h.reg] with y hy
  have hd := L.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt
  change L (D a u y) = fderiv ℝ (L ∘ u) y a
  rw [hd.fderiv]
  rfl

lemma Projects.iter (h : Projects L x u v) (a : E) (j : ℕ) :
    Projects L x ((D a)^[j] u) ((D a)^[j] v) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact ih.diff a

lemma Projects.word {I : Type} (h : Projects L x u v) (a : I → E) (w : List I) :
    Projects L x (w.foldr (fun i f => D (a i) f) u)
      (w.foldr (fun i f => D (a i) f) v) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.diff _

def component (A : ℂ →L[ℝ] ℝ) : CVec N →L[ℝ] Vec N :=
  ContinuousLinearMap.pi fun i => A.comp (ContinuousLinearMap.proj i)

omit [NormedSpace ℝ E] in
lemma separate {w : E → CVec N}
    (h : ∀ L : CVec N →L[ℝ] Vec N, L ∘ u =ᶠ[𝓝 x] L ∘ w) : u =ᶠ[𝓝 x] w := by
  filter_upwards [h (component Complex.reCLM), h (component Complex.imCLM)] with y hr hi
  exact funext fun i => Complex.ext (congrFun hr i) (congrFun hi i)
end

variable {L : CVec N →L[ℝ] Vec N} {u : Chart n → CVec N} {v : Chart n → Vec N}
  {b : Chart n → ℝ} {a : Fin n → Chart n → ℝ}

lemma Projects.along (h : Projects L q u v) (hr : ∞ ≤ r) (hb : Reg r q b)
    (ha : ∀ i, Reg r q (a i)) : Projects L q (Cfield b a u) (field b a v) := by
  constructor
  · apply regAdd (regSmul (smooth hr hb) (h.diff _).reg)
    have H (I : Finset (Fin n)) : Reg ∞ q (∑ i ∈ I, a i • D (X i) u) := by
      induction I using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Eventually.of_forall fun _ => contDiffAt_const
      | @insert i I hi ih =>
        rw [Finset.sum_insert hi]
        exact regAdd (regSmul (smooth hr (ha i)) (h.diff _).reg) ih
    exact H _
  · filter_upwards [(h.diff (T n)).eq, eventually_all.mpr fun i => (h.diff (X i)).eq]
      with y ht hx
    simp only [Function.comp_apply] at ht hx
    simp only [Function.comp_apply,Cfield,field,Pi.add_apply,Finset.sum_apply,Pi.smul_apply',
      map_add,map_sum,map_smul,ht,hx]

lemma projectLower {d : CData n N} {e' : Data n N}
    (h : ∀ j, Projects L p (d j) (e' j)) (t : Row n) :
    L ∘ Clower d t =ᶠ[𝓝 p] lower e' t := by
  induction t with
  | zero => exact Eventually.of_forall fun _ => map_zero L
  | term c l w =>
    have he : L ∘ Ctang w (d l) =ᶠ[𝓝 p] tang w (e' l) := ((h l).word e w).eq
    filter_upwards [he] with x hx
    simp only [Function.comp_apply] at hx
    simp only [Clower,lower,Function.comp_apply,Pi.smul_apply',map_smul,hx]
  | add t s ih ik =>
    filter_upwards [ih,ik] with x hx hy
    simp only [Function.comp_apply] at hx hy
    simp only [Clower,lower,Function.comp_apply,Pi.add_apply,map_add,hx,hy]

lemma traceTransfer (hr : ∞ ≤ r) (hb : Reg r (p,0) b) (ha : ∀ i, Reg r (p,0) (a i))
    {R : ℕ → Row n} (j : ℕ) (hu : Reg ∞ (p,0) u)
    (he : ∀ v : Chart n → Vec N, Reg ∞ (p,0) v →
      tr ((field b a)^[j] v) =ᶠ[𝓝 p] forward b R (normal v) j) :
    tr ((Cfield b a)^[j] u) =ᶠ[𝓝 p] Cforward b R (Cnormal u) j := by
  apply separate
  intro L
  have h : Projects L (p,0) u (L ∘ u) := ⟨hu,.rfl⟩
  have along (k : ℕ) : Projects L (p,0) ((Cfield b a)^[k] u) ((field b a)^[k] (L ∘ u)) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ih.along hr hb ha
  have hn (k : ℕ) : Projects L p (Cnormal u k) (normal (L ∘ u) k) :=
    ⟨regTr (h.iter (T n) k).reg, (h.iter (T n) k).eq.comp_tendsto (incl p)⟩
  refine ((along j).eq.comp_tendsto (incl p)).trans ((he _ (projReg L hu)).trans ?_)
  filter_upwards [(hn j).eq,projectLower hn (R j)] with x hx hy
  simp only [Function.comp_apply] at hx hy
  simp only [Cforward,forward,Function.comp_apply,Pi.add_apply,Pi.smul_apply',map_add,
    map_smul,hx,hy]

def forget (N : ℕ) : CMat N →L[ℝ] (CVec N →L[ℝ] CVec N) :=
  ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ

lemma raiseValid (hs : CValid r q m s) : CValid r q (m+1) s := by
  induction s with
  | src => exact hs
  | atom l w => simp only [CValid] at *; omega
  | add _ _ ih ik => exact ⟨ih hs.1, ik hs.2⟩
  | app _ _ ih => exact ⟨hs.1, ih hs.2⟩

lemma dtValid (hr : ∞ ≤ r) (hs : CValid r q m s) : CValid r q (m+1) (Cdt s) := by
  induction s with
  | src f => exact regD hr hs _
  | atom l w => simp only [Cdt, CValid] at *; omega
  | add _ _ ih ik => exact ⟨ih hs.1, ik hs.2⟩
  | app A t ih => exact ⟨⟨regD hr hs.1 _, raiseValid hs.2⟩,hs.1,ih hs.2⟩

lemma jetReg (hr : ∞ ≤ r) (hs : CValid r (p,0) m s) {d : CData n N}
    (hd : CRegular r p m d) : Reg r p (CatZero d s) := by
  induction s with
  | src f => exact regTr hs
  | atom l w =>
    change Reg r p (Ctang w (d l))
    have h := hd l hs.1
    clear hs
    induction w with
    | nil => exact h
    | cons i w ih => exact regD hr ih _
  | add _ _ ih ik => exact regAdd (ih hs.1) (ik hs.2)
  | app A t ih =>
    filter_upwards [regTr hs.1, ih hs.2] with x hx hy
    exact ((forget N).contDiff.contDiffAt.comp x hx).clm_apply hy

lemma jetEq (hs : CValid r (p,0) m s) {d v : CData n N}
    (hd : CAgree p m d v) : CatZero d s =ᶠ[𝓝 p] CatZero v s := by
  induction s with
  | src => exact EventuallyEq.rfl
  | atom l w =>
    change Ctang w (d l) =ᶠ[𝓝 p] Ctang w (v l)
    have h := hd l hs.1
    clear hs
    induction w with
    | nil => exact h
    | cons i w ih => exact eqD ih _
  | add _ _ ih ik => exact (ih hs.1).add (ik hs.2)
  | app A t ih =>
    filter_upwards [ih hs.2] with x hx
    simp only [CatZero,hx]

def build (m : ℕ) (s : CExpr n N) (d : CData n N) (j : ℕ) : Space n → CVec N :=
  if j < m then d j else
    CatZero (fun l => if _h : l < j then build m s d l else 0) (Cdt^[j-m] s)
termination_by j

lemma iterValid (hr : ∞ ≤ r) (hs : CValid r q m s) (k : ℕ) :
    CValid r q (m+k) (Cdt^[k] s) := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply', ← Nat.add_assoc]; exact dtValid hr ih

lemma construct (hr : ∞ ≤ r) (hs : CValid r (p,0) m s) (d : CData n N)
    (hd : CRegular r p m d) :
    ∃ v, CAgree p m v d ∧ (∀ j, Reg r p (v j)) ∧ CFormal p m s v := by
  refine ⟨build m s d, ?_, ?_, ?_⟩
  · intro j hj
    rw [build, ite_eq_left hj]
  · intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rw [build]
      split
      · exact hd j (by assumption)
      · apply jetReg hr (iterValid hr hs (j-m))
        intro l hl
        have h : l < j := by omega
        simp only [dite_eq_left h]
        exact ih l h
  · intro k
    rw [build, ite_eq_right (by omega : ¬ m+k < m), Nat.add_sub_cancel_left]
    apply jetEq (iterValid hr hs k)
    intro l hl
    simp [hl]

lemma unique (hr : ∞ ≤ r) (hs : CValid r (p,0) m s)
    (d v : CData n N) (h : CAgree p m d v) (hd : CFormal p m s d) (hv : CFormal p m s v)
    (j : ℕ) : d j =ᶠ[𝓝 p] v j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < m
    · exact h j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    exact (hd k).trans ((jetEq (iterValid hr hs k) ih).trans (hv k).symm)

def liftRow : Row n → CExpr n N
| .zero => .src 0
| .term c l w => .app (c • (1 : Chart n → CMat N)) (.atom l w)
| .add a b => .add (liftRow a) (liftRow b)

lemma liftValid {j : ℕ} {a : Row n} (ha : Good r q j a) (hj : j ≤ m) :
    CValid r q m (liftRow (N := N) a) := by
  induction a with
  | zero => exact Eventually.of_forall fun _ => contDiffAt_const
  | term c l w =>
    exact ⟨regSmul ha.1 (Eventually.of_forall fun _ => contDiffAt_const),
      ha.2.1.trans_le hj, ha.2.2.trans hj⟩
  | add a b ih ik => exact ⟨ih ha.1,ik ha.2⟩


lemma liftZero (d : CData n N) (t : Row n) : CatZero d (liftRow t) = Clower d t := by
  induction t with
  | zero => rfl
  | term => rfl
  | add t s ih ik => simp [liftRow,CatZero,Clower,ih,ik]

variable {R : ℕ → Row n} {d z : CData n N}

lemma lowReg (hr : ∞ ≤ r) {t : Row n} (ht : Good r (p,0) m t)
    (hd : CRegular r p m d) : Reg r p (Clower d t) := by
  rw [← liftZero]
  exact jetReg hr (liftValid ht le_rfl) hd

lemma lowEq {t : Row n} (ht : Good r (p,0) m t) (hd : CAgree p m d z) :
    Clower d t =ᶠ[𝓝 p] Clower z t := by
  rw [← liftZero,← liftZero]
  exact jetEq (liftValid ht le_rfl) hd

def recover (b : Chart n → ℝ) (R : ℕ → Row n) (z : CData n N) (j : ℕ) : Space n → CVec N :=
  (tr b ^ j)⁻¹ • (z j - Clower (fun l => if _h : l < j then recover b R z l else 0) (R j))
termination_by j

lemma recovery (hr : ∞ ≤ r) (hb : Reg r (p,0) b) (hn : b (p,0) ≠ 0)
    (hR : ∀ j, Good r (p,0) j (R j)) (hz : CRegular r p m z) :
    CRegular r p m (recover b R z) ∧ CAgree p m (Cforward b R (recover b R z)) z := by
  constructor
  · intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      rw [recover]
      apply regSmul
      · filter_upwards [diagReg hb j,diagNe hb hn j] with x hx hy
        exact hx.inv hy
      · have hd : CRegular r p j (fun l => if l < j then recover b R z l else 0) := by
          intro l hl
          simp only [ite_eq_left hl]
          exact ih l hl (hl.trans hj)
        filter_upwards [hz j hj,lowReg hr (hR j) hd] with x hx hy
        exact hx.sub hy
  · intro j _
    have hd : CAgree p j (fun l => if l < j then recover b R z l else 0) (recover b R z) := by
      intro l hl
      simp [hl]
    filter_upwards [lowEq (hR j) hd,diagNe hb hn j] with x hx hy
    simp only [Cforward,Pi.add_apply,Pi.smul_apply']
    rw [recover]
    simp only [Pi.smul_apply',Pi.inv_apply,Pi.sub_apply,dite_eq_ite,hx,smul_inv_smul₀ hy,
      sub_add_cancel]

theorem Cconversion : CConversion := by
  intro n N r hr p b a hb ha hn
  obtain ⟨R,hR,he,_⟩ := conversion n N r hr p b a hb ha hn
  refine ⟨R,hR,fun _ hu j => traceTransfer hr hb ha j hu (fun v hv => he v hv j),
    fun m => ⟨?_,?_,fun z hz => ⟨recover b R z,recovery hr hb hn hR hz⟩⟩⟩
  · intro d hd j hj
    exact regAdd (regSmul (diagReg hb j) (hd j hj))
      (lowReg hr (hR j) (fun l hl => hd l (hl.trans hj)))
  · intro d z
    constructor
    · intro h j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj
        have hh : CAgree p j d z := fun l hl => ih l hl (hl.trans hj)
        filter_upwards [h j hj,lowEq (hR j) hh,diagNe hb hn j] with x hx hy hz
        simp only [Cforward,Pi.add_apply,Pi.smul_apply',hy,add_left_inj] at hx
        exact smul_right_injective (CVec N) hz hx
    · intro h j hj
      exact ((EventuallyEq.refl _ (tr b ^ j)).smul (h j hj)).add
        (lowEq (hR j) (fun l hl => h l (hl.trans hj)))


def Cambient (u : Chart n → CVec N) : Row n → Chart n → CVec N
| .zero => 0
| .term c l w => c • (w.foldr (fun i f => D (X i) f) ((D (T n))^[l] u))
| .add s t => Cambient u s + Cambient u t

lemma projectAmbient (h : Projects L q u v) (t : Row n) :
    L ∘ Cambient u t =ᶠ[𝓝 q] ambient v t := by
  induction t with
  | zero => exact Eventually.of_forall fun _ => map_zero L
  | term c l w =>
    filter_upwards [((h.iter (T n) l).word X w).eq] with x hx
    change L (c x • _) = c x • _
    rw [map_smul]
    exact congrArg (fun z : Vec N => c x • z) hx
  | add t s ih ik =>
    filter_upwards [ih,ik] with x hx hy
    simp only [Function.comp_apply] at hx hy
    simp only [Cambient,ambient,Function.comp_apply,Pi.add_apply,map_add,hx,hy]

lemma wordExpand (hr : ∞ ≤ r) (hg : Reg r p g) (w : Word n) :
    ∃ t, Good r (p,0) w.length t ∧ ∀ u : Chart n → CVec N, Reg ∞ (p,0) u →
      Cpartials w (u ∘ flat g) ∘ back g =ᶠ[𝓝 (p,0)]
        power g w • (D (T n))^[w.length] u + Cambient u t := by
  obtain ⟨t,ht,he⟩ := D01_01.wordExpand (N := N) hr hg w
  refine ⟨t,ht, fun u hu => separate fun L => ?_⟩
  have h : Projects L (p,0) u (L ∘ u) := ⟨hu,.rfl⟩
  have tf : Tendsto (flat g) (𝓝 (p,g p)) (𝓝 (p,0)) := by
    simpa [flat] using (charts hg).1.self_of_nhds.continuousAt.tendsto
  have tb : Tendsto (back g) (𝓝 (p,0)) (𝓝 (p,g p)) := by
    simpa [back] using (charts hg).2.self_of_nhds.continuousAt.tendsto
  have hf : Projects L (p,g p) (u ∘ flat g) ((L ∘ u) ∘ flat g) := by
    refine ⟨?_,.rfl⟩
    filter_upwards [tf.eventually hu, smooth hr (charts hg).1] with y hy hz
    exact hy.comp y hz
  refine ((hf.word axis w).eq.comp_tendsto tb).trans ((he _ (projReg L hu)).trans ?_)
  filter_upwards [(h.iter (T n) w.length).eq,projectAmbient h t] with x hx hy
  simp only [Function.comp_apply] at hx hy
  simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply',map_add,map_smul,hx,hy]

lemma liftEval (u : Chart n → CVec N) (y : Chart n) (a : Row n) :
    Ceval u y (liftRow a) = Cambient u a y := by
  induction a with
  | zero => rfl
  | term c l w => rfl
  | add a b ih ik => simp [liftRow,Ceval,Cambient,ih,ik]

lemma realSmul (A : CMat N) (c : ℝ) (x : CVec N) : A (c • x) = c • A x :=
  map_smul (A.restrictScalars ℝ) c x

lemma systemExpand (hr : ∞ ≤ r) (hg : Reg r p g) {P : CSystem n N}
    (hp : Ccoeff r (p,g p) m P) :
    Reg r (p,0) (Clead g m P) ∧ ∃ s : CExpr n N, CValid r (p,0) m s ∧
    ∀ u : Chart n → CVec N, Reg ∞ (p,0) u → ∀ᶠ y in 𝓝 (p,0),
      Cact (u ∘ flat g) (back g y) P =
        Clead g m P y ((D (T n))^[m] u y) + Ceval u y s := by
  induction P with
  | nil =>
    refine ⟨Eventually.of_forall fun _ => contDiffAt_const,.src 0,
      Eventually.of_forall fun _ => contDiffAt_const,fun u _ => ?_⟩
    simp [Cact,Clead,Ceval]
  | cons z P ih =>
    obtain ⟨A,w⟩ := z
    obtain ⟨hl,s,hs,he⟩ := ih hp.2.2
    obtain ⟨t,ht,et⟩ := wordExpand (N := N) hr hg w
    have ha := pull hg hp.1
    have hw := hp.2.1
    have hv := liftValid (N := N) ht hw
    have hc := powerReg hr hg w
    rw [Clead]
    by_cases h : w.length = m
    · rw [ite_eq_left h]
      refine ⟨regAdd (regSmul hc ha) hl,
        .add (.app (A ∘ back g) (liftRow t)) s, ⟨⟨ha,hv⟩,hs⟩,fun u hu => ?_⟩
      filter_upwards [et u hu,he u hu] with y hy hz
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply',h] at hy
      simp only [Cact,hy,hz,Ceval,liftEval,Function.comp_apply,Pi.add_apply,Pi.smul_apply',
        add_apply,smul_apply,map_add,realSmul]
      abel
    · rw [ite_eq_right h, zero_add]
      have hlt := lt_of_le_of_ne hw h
      refine ⟨hl,.add (.app (A ∘ back g)
        (.add (.app (power g w • (1 : Chart n → CMat N)) (.atom w.length [])) (liftRow t))) s,
        ⟨⟨ha,⟨⟨regSmul hc (Eventually.of_forall fun _ => contDiffAt_const),
          hlt,by simpa using hw⟩,hv⟩⟩,hs⟩,fun u hu => ?_⟩
      filter_upwards [et u hu,he u hu] with y hy hz
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply'] at hy
      simp only [Cact,hy,hz,Ceval,liftEval,Function.comp_apply,Pi.smul_apply',
        smul_apply,Pi.one_apply,one_apply_eq_self,List.foldr_nil]
      abel

lemma isolate {A : CMat N} (ha : IsUnit A) (u v f : CVec N) :
    A u + v = f ↔ u = Ring.inverse A (f + (-1 : CMat N) v) := by
  simp only [neg_apply,one_apply_eq_self,← sub_eq_add_neg]
  rw [← eq_sub_iff_add_eq]
  constructor
  · intro h
    rw [← h]
    change u = (Ring.inverse A * A) u
    rw [Ring.inverse_mul_cancel A ha]; rfl
  · intro h
    rw [h]
    change (A * Ring.inverse A) (f-v) = _
    rw [Ring.mul_inverse_cancel A ha]; rfl

theorem main : CResult := by
  refine ⟨Cconversion,?_⟩
  intro n N m _ r hr p g P f hg hp hf hn
  obtain ⟨hl,s,hs,he⟩ := systemExpand hr hg hp
  have ho : ∀ᶠ y in 𝓝 (p,0), IsUnit (Clead g m P y) :=
    hl.self_of_nhds.continuousAt.eventually (Units.isOpen.eventually_mem hn)
  have hi : Reg r (p,0) (fun y => Ring.inverse (Clead g m P y)) := by
    filter_upwards [ho,hl] with y hy hz
    exact (contDiffAt_ringInverse ℝ hy.unit).comp y hz
  let t : CExpr n N := .app (fun y => Ring.inverse (Clead g m P y))
    (.add (.src (f ∘ back g)) (.app (fun _ => -1) s))
  have ht : CValid r (p,0) m t :=
    ⟨hi,pull hg hf,Eventually.of_forall fun _ => contDiffAt_const,hs⟩
  refine ⟨(charts hg).1,(charts hg).2,fun y => ⟨fb g y,bf g y⟩,hi,t,ht,?_,
    construct hr ht,unique hr ht,fun k => ?_⟩
  · intro u hu
    filter_upwards [he u hu,ho] with y hy hz
    rw [hy]
    exact isolate hz _ _ _
  · have hk := iterValid hr ht k
    exact ⟨hk,fun _ => jetReg hr hk,fun _ _ => jetEq hk⟩


/-- Complex horizontal derivatives commute with normal differentiation and restriction
by applying the real identities to both components. -/
def Chorizontal (w : List (Fin n)) (u : Chart n → CVec N) :=
  w.foldr (fun i f => D (X i) f) u

lemma Ccommute (hu : Reg ∞ q u) (w : List (Fin n)) :
    D (T n) (Chorizontal w u) =ᶠ[𝓝 q] Chorizontal w (D (T n) u) := by
  apply separate
  intro L
  have h : Projects L q u (L ∘ u) := ⟨hu,.rfl⟩
  exact ((h.word X w).diff (T n)).eq.trans ((commute (projReg L hu) w).trans
    ((h.diff (T n)).word X w).eq.symm)

lemma Crestrict (hu : Reg ∞ (p,0) u) (w : List (Fin n)) :
    tr (Chorizontal w u) =ᶠ[𝓝 p] Ctang w (tr u) := by
  apply separate
  intro L
  have h : Projects L (p,0) u (L ∘ u) := ⟨hu,.rfl⟩
  have ht : Projects L p (tr u) (tr (L ∘ u)) := ⟨regTr hu,.rfl⟩
  exact ((h.word X w).eq.comp_tendsto (incl p)).trans
    ((restrictHor (projReg L hu) w).trans (ht.word e w).eq.symm)

lemma CnormReg (hu : Reg ∞ q u) (j : ℕ) : Reg ∞ q ((D (T n))^[j] u) :=
  (Projects.iter (L := (0 : CVec N →L[ℝ] Vec N)) (v := (0 : CVec N →L[ℝ] Vec N) ∘ u)
    ⟨hu,.rfl⟩ (T n) j).reg

/-- Evaluation of a normal-form expression on a complex field. -/
def value (u : Chart n → CVec N) (s : CExpr n N) := fun y => Ceval u y s



lemma valueSmooth (hr : ∞ ≤ r) (hs : CValid r q m s) (hu : Reg ∞ q u) :
    Reg ∞ q (value u s) := by
  induction s with
  | src f => exact smooth hr hs
  | atom l w => exact (Projects.word (L := (0 : CVec N →L[ℝ] Vec N))
      (v := (0 : CVec N →L[ℝ] Vec N) ∘ ((D (T n))^[l] u)) ⟨CnormReg hu l,.rfl⟩ X w).reg
  | add a b ih ik => exact regAdd (ih hs.1) (ik hs.2)
  | app A a ih =>
    filter_upwards [smooth hr hs.1,ih hs.2] with y hy hz
    exact ((forget N).contDiff.contDiffAt.comp y hy).clm_apply hz

lemma valueDt (hr : ∞ ≤ r) (hs : CValid r q m s) (hu : Reg ∞ q u) :
    D (T n) (value u s) =ᶠ[𝓝 q] value u (Cdt s) := by
  induction s with
  | src => exact EventuallyEq.rfl
  | atom l w =>
    change D (T n) (Chorizontal w ((D (T n))^[l] u)) =ᶠ[𝓝 q]
      Chorizontal w ((D (T n))^[l+1] u)
    rw [Function.iterate_succ_apply']
    exact Ccommute (CnormReg hu l) w
  | add a b ih ik =>
    refine EventuallyEq.trans ?_ ((ih hs.1).add (ik hs.2))
    filter_upwards [valueSmooth hr hs.1 hu,valueSmooth hr hs.2 hu] with y hy hz
    have h := ((hy.differentiableAt (by simp)).hasFDerivAt.add
      (hz.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (value u a + value u b) y (T n) = _
    rw [h]
    rfl
  | app A a ih =>
    filter_upwards [smooth hr hs.1,valueSmooth hr hs.2 hu,ih hs.2] with y hy hz he
    have h := (((forget N).hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).clm_apply
      (hz.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (fun z => (forget N ∘ A) z (value u a z)) y (T n) = _
    rw [h]
    change A y (D (T n) (value u a) y) + D (T n) A y (value u a y) =
      D (T n) A y (value u a y) + A y (value u (Cdt a) y)
    rw [he,add_comm]

lemma valueTrace (hu : Reg ∞ (p,0) u) (s : CExpr n N) :
    tr (value u s) =ᶠ[𝓝 p] CatZero (Cnormal u) s := by
  induction s with
  | src => exact EventuallyEq.rfl
  | atom l w => exact Crestrict (CnormReg hu l) w
  | add a b ih ik => exact ih.add ik
  | app A a ih =>
    filter_upwards [ih] with x hx
    exact congrArg (A (x,0)) hx

/-- Every smooth solution of the isolated equation has exactly the formal jet. -/
theorem formalOfSolution (hr : ∞ ≤ r) (hs : CValid r (p,0) m s) (hu : Reg ∞ (p,0) u)
    (he : (D (T n))^[m] u =ᶠ[𝓝 (p,0)] value u s) :
    CFormal p m s (Cnormal u) := by
  have h (k : ℕ) : (D (T n))^[m+k] u =ᶠ[𝓝 (p,0)] value u (Cdt^[k] s) := by
    induction k with
    | zero => exact he
    | succ k ih =>
      rw [← Nat.add_assoc,Function.iterate_succ_apply',Function.iterate_succ_apply' Cdt]
      exact (eqD ih _).trans (valueDt hr (iterValid hr hs k) hu)
  intro k
  exact ((h k).comp_tendsto (incl p)).trans (valueTrace hu _)

end ComplexJets
theorem complexResult : Spec.CResult := ComplexJets.main
end FourVolumes.EQ01.D01_01
