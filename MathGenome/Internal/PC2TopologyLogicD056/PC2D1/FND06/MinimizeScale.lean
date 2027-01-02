import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.MinimizeScale
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_01

namespace PC2D1.FND06.MinimizeScale
open PC2D1.FND05.SequenceTrees Projective ProjectiveScale Spaces Filter Set D01_01
universe u v w
variable {X : Type u} {B : Set (X × Baire)} {φ : ℕ → B → Ordinal.{v}}

theorem position_le {D : Type u} {K : Type w} [LinearOrder K] [WellFoundedLT K]
    (f : D → K) (x y : D) : position f x ≤ position f y ↔ f x ≤ f y := by
  let r := fun a b => f a < f b
  let : WellFounded r := InvImage.wf f wellFounded_lt
  change WellFounded.rank r x ≤ WellFounded.rank r y ↔ _
  constructor
  · exact fun h => le_of_not_gt fun h' => h.not_gt (WellFounded.rank_lt_of_rel (r := r) h')
  intro h
  by_contra! h'
  rw [WellFounded.rank_eq r x, Ordinal.lt_iSup_iff] at h'
  obtain ⟨z,hz⟩ := h'
  exact (Order.succ_le_of_lt (WellFounded.rank_lt_of_rel (r := r)
    (a := z.val) (b := y) (lt_of_lt_of_le z.property h))).not_gt hz

private theorem step (φ : ℕ → B → Ordinal.{v}) (i : ℕ) (a b : B) :
    code φ (i+1) a ≤ code φ (i+1) b ↔
    toLex (code φ i a, toLex (φ i a, a.val.2 i)) ≤
    toLex (code φ i b, toLex (φ i b, b.val.2 i)) := by
  rw [code, position_le]

private theorem parts {i : ℕ} {a b : B} (h : code φ (i+1) a = code φ (i+1) b) :
    φ i a = φ i b ∧ a.val.2 i = b.val.2 i := by
  have e := le_antisymm ((step φ i a b).mp h.le) ((step φ i b a).mp h.ge)
  simpa using congrArg (fun t => ofLex (ofLex t).2) e

private theorem trunc {i j : ℕ} {a b : B} (h : i ≤ j)
    (e : code φ j a ≤ code φ j b) : code φ i a ≤ code φ i b := by
  induction h with
  | refl => exact e
  | step h ih => exact ih (Prod.Lex.monotone_fst _ _ ((step _ _ _ _).mp e))

variable [TopologicalSpace X]

private theorem limitCode (hs : IsScale B φ) (z : ℕ → B) (x : X)
    (a : ℕ → Ordinal.{u}) (hx : Tendsto (fun j => (z j).val.1) atTop (nhds x))
    (ha : ∀ i, ∀ᶠ j in atTop, code φ (i+1) (z j) = a i) :
    ∃ b : B, b.val.1 = x ∧ ∀ i, code φ (i+1) b ≤ a i := by
  choose k hk using fun i => (ha i).exists
  let y : Baire := fun i => (z (k i)).val.2 i
  have he (i : ℕ) : ∀ᶠ j in atTop, φ i (z j) = φ i (z (k i)) ∧ (z j).val.2 i = y i :=
    (ha i).mono fun _ h => parts (h.trans (hk i).symm)
  have hy : Tendsto (fun j => (z j).val.2) atTop (nhds y) :=
    tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ((he i).mono fun _ h => h.2.symm)
  obtain ⟨hb,hl⟩ := hs z (x,y) (fun i => φ i (z (k i))) (hx.prodMk_nhds hy)
    (fun i => (he i).mono fun _ h => h.1)
  let b : B := ⟨(x,y),hb⟩
  have bound (i : ℕ) : ∀ᶠ j in atTop, code φ i b ≤ code φ i (z j) := by
    induction i with
    | zero => simp [code]
    | succ i ih =>
      filter_upwards [ih,he i] with j hj h
      apply (step _ _ _ _).mpr
      apply Prod.Lex.toLex_le_toLex.mpr
      rcases hj.lt_or_eq with l|e
      · exact Or.inl l
      refine Or.inr ⟨e, Prod.Lex.toLex_le_toLex.mpr ?_⟩
      have hh : φ i b ≤ φ i (z j) := (hl i).trans_eq h.1.symm
      exact hh.lt_or_eq.imp_right fun ee => ⟨ee,h.2.ge⟩
  refine ⟨b,rfl,fun i => ?_⟩
  obtain ⟨j,h,h'⟩ := ((bound (i+1)).and (ha i)).exists
  exact h.trans_eq h'

theorem uniform (hs : IsScale B φ) : IsUniformization B (graph φ) := by
  refine ⟨fun p h => h.choose, ?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hx
  have hm (i : ℕ) : ∃ b : B, b.val.1 = x ∧ ∀ c : B, c.val.1 = x →
      code φ (i+1) b ≤ code φ (i+1) c := by
    obtain ⟨_,⟨b,hb,rfl⟩,h⟩ := wellFounded_lt.has_min
      (code φ (i+1) '' {b : B | b.val.1 = x}) ⟨_,⟨(x,y),hy⟩,rfl,rfl⟩
    exact ⟨b,hb,fun c hc => le_of_not_gt (h _ ⟨c,hc,rfl⟩)⟩
  choose z hz hmin using hm
  have hconv : Tendsto (fun j => (z j).val.1) atTop (nhds x) := by
    simp only [hz]
    exact tendsto_const_nhds
  obtain ⟨b,hb,h⟩ := limitCode hs z x (fun i => code φ (i+1) (z i)) hconv (by
    intro i
    filter_upwards [eventually_ge_atTop i] with j hj
    exact le_antisymm (trunc (Nat.succ_le_succ hj) (hmin j _ (hz i))) (hmin i _ (hz j)))
  have bg : b.val ∈ graph φ := ⟨b.property,fun i c hc =>
    (h i).trans (hmin i c (hc.trans hb))⟩
  refine ⟨b.val.2,by rw [← hb]; exact bg,?_⟩
  rintro w ⟨hw,hw'⟩
  funext i
  exact (parts (le_antisymm (hw' i b hb) ((h i).trans (hmin i ⟨(x,w),hw⟩ rfl)))).2

theorem projectedLimit (hs : IsScale B φ) (s : dom B → B)
    (h : ∀ x, (s x).val.1 = x.val ∧ (s x).val ∈ graph φ) :
    IsScale (dom B) (fun i x => code φ (i+1) (s x)) := by
  intro z x a hx ha
  obtain ⟨b,hb,hl⟩ := limitCode hs (fun j => s (z j)) x a
    (by simp only [fun x => (h x).1]; exact hx) ha
  have hd : x ∈ dom B := ⟨b.val.2,by rw [← hb]; exact b.property⟩
  obtain ⟨_,hg⟩ := (h ⟨x,hd⟩).2
  exact ⟨hd,fun i => (hg i b (hb.trans (h ⟨x,hd⟩).1.symm)).trans (hl i)⟩

variable [PolishSpace X] {n : ℕ+}

private theorem pull {Y : Type w} [TopologicalSpace Y] [PolishSpace Y]
    {A : Set Y} (h : pi n A) (f : X → Y) (hf : Continuous f) :
    pi n {x | f x ∈ A} := by
  borelize X Y
  exact pi_preimage n hf.measurable h

private theorem conjP {p q : X → Prop} (hp : pi n {x | p x}) (hq : pi n {x | q x}) :
    pi n {x | p x ∧ q x} := by
  have e : {x | p x ∧ q x} = ⋂ i : Bool, if i then {x | p x} else {x | q x} := by
    ext; simp [and_comm]
  rw [e]
  apply pi_iInter
  intro i
  cases i <;> assumption

private theorem disjP {p q : X → Prop} (hp : pi n {x | p x}) (hq : pi n {x | q x}) :
    pi n {x | p x ∨ q x} := by
  have e : {x | p x ∨ q x} = ⋃ i : Bool, if i then {x | p x} else {x | q x} := by
    ext; simp [or_comm]
  rw [e]
  apply pi_iUnion
  intro i
  cases i <;> assumption

private theorem closedP {A : Set X} (h : IsClosed A) : pi n A := by
  induction n with
  | one =>
    borelize X
    exact C02_01.analytic_of_borel h.measurableSet.compl
  | succ n ih => exact (promotion n (.inr ih)).2

private theorem allP {p : X → Baire → Prop} (h : pi n {z : X × Baire | p z.1 z.2}) :
    pi n {x | ∀ y, p x y} := by
  have e : {x | ∀ y, p x y}ᶜ = Prod.fst '' {z : X × Baire | p z.1 z.2}ᶜ := by
    ext; simp
  unfold Projective.pi Analytic.dual
  rw [e]
  exact sigma_projection n h

private def extRel (r : B → B → Prop) : Set ((X × Baire) × X × Baire) :=
  {p | ∃ h : p.1 ∈ B, p.2 ∉ B ∨ ∃ k : p.2 ∈ B, r ⟨p.1,h⟩ ⟨p.2,k⟩}

private theorem lexP {r s : B → B → Prop} {t : (X × Baire) × X × Baire → Prop}
    (hr : pi n (extRel r)) (hs : pi n (extRel s)) (ht : pi n {p | t p}) :
    pi n (extRel fun a b : B => r a b ∨ s a b ∧ t (a.val,b.val)) := by
  have e : (extRel fun a b : B => r a b ∨ s a b ∧ t (a.val,b.val)) =
      {p | p ∈ extRel r ∨ p ∈ extRel s ∧ t p} := by
    ext ⟨a,b⟩
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> simp [extRel,ha,hb]
  rw [e]
  exact disjP hr (conjP hs ht)

private theorem digitP (hs : IsGammaScale (pi n) B φ) (i : ℕ) (d : ℕ → ℕ → Prop) :
    pi n (extRel fun a b : B => φ i a < φ i b ∨ φ i a ≤ φ i b ∧ d (a.val.2 i) (b.val.2 i)) := by
  apply lexP (t := fun p => d (p.1.2 i) (p.2.2 i))
  · exact pull hs.2.2 (fun p => (i,p)) (by fun_prop)
  · exact pull hs.2.1 (fun p => (i,p)) (by fun_prop)
  · have h : IsClosed {p : ℕ × ℕ | d p.1 p.2} := isClosed_discrete _
    exact closedP (h.preimage (f := fun p : (X × Baire) × X × Baire =>
      (p.1.2 i,p.2.2 i)) (by fun_prop))

private theorem lexRewrite {A : Type*} [LinearOrder A] (x y : A) (p : Prop) :
    (x < y ∨ x = y ∧ p) ↔ (x < y ∨ x ≤ y ∧ p) := by
  rcases lt_trichotomy x y with h|h|h
  · simp [h]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']

omit [TopologicalSpace X] [PolishSpace X] in
private theorem stepLT (φ : ℕ → B → Ordinal.{v}) (i : ℕ) (a b : B) :
    code φ (i+1) a < code φ (i+1) b ↔
    toLex (code φ i a, toLex (φ i a, a.val.2 i)) <
    toLex (code φ i b, toLex (φ i b, b.val.2 i)) := by
  rw [← not_le,step,not_le]

omit [TopologicalSpace X] [PolishSpace X] in
private theorem onB (r : B → B → Prop) (a b : B) :
    (a.val,b.val) ∈ extRel r ↔ r a b := by
  simp [extRel,a.property,b.property]

private theorem finiteP (hs : IsGammaScale (pi n) B φ) (i : ℕ) :
    pi n (extRel fun a b : B => code φ (i+1) a ≤ code φ (i+1) b) ∧
    pi n (extRel fun a b : B => code φ (i+1) a < code φ (i+1) b) := by
  induction i with
  | zero =>
    constructor
    · simp only [step,Prod.Lex.toLex_le_toLex,lexRewrite,show code φ 0 = fun _ => 0 from rfl,
        lt_self_iff_false,true_and,false_or]
      exact digitP hs 0 (· ≤ ·)
    · simp only [stepLT,Prod.Lex.toLex_lt_toLex,lexRewrite,show code φ 0 = fun _ => 0 from rfl,
        lt_self_iff_false,true_and,false_or]
      exact digitP hs 0 (· < ·)
  | succ i ih =>
    have aux (d : ℕ → ℕ → Prop) := lexP ih.2 ih.1
      (t := fun p => p ∈ extRel (fun a b : B => φ (i+1) a < φ (i+1) b ∨
        φ (i+1) a ≤ φ (i+1) b ∧ d (a.val.2 (i+1)) (b.val.2 (i+1)))) (digitP hs (i+1) d)
    simp only [onB] at aux
    constructor
    · rw [show (fun a b : B => code φ (i+1+1) a ≤ code φ (i+1+1) b) = _ from
        funext fun a => funext fun b => propext (step φ (i+1) a b)]
      simp only [Prod.Lex.toLex_le_toLex,lexRewrite]
      exact aux (· ≤ ·)
    · rw [show (fun a b : B => code φ (i+1+1) a < code φ (i+1+1) b) = _ from
        funext fun a => funext fun b => propext (stepLT φ (i+1) a b)]
      simp only [Prod.Lex.toLex_lt_toLex,lexRewrite]
      exact aux (· < ·)

theorem graph_pi (hs : IsGammaScale (pi n) B φ) : pi n (graph φ) := by
  let A := fun i => extRel (fun a b : B => code φ (i+1) a ≤ code φ (i+1) b)
  have e : graph φ = ⋂ i : ℕ, {p : X × Baire | ∀ y, (p,p.1,y) ∈ A i} := by
    ext p
    simp only [mem_iInter,mem_ofPred_eq]
    constructor
    · rintro ⟨hp,h⟩ i y
      refine ⟨hp,or_iff_not_imp_left.mpr fun hy => ?_⟩
      exact ⟨not_not.mp hy,h i _ rfl⟩
    · intro h
      refine ⟨(h 0 p.2).choose,?_⟩
      rintro i ⟨⟨x,y⟩,hz⟩ (rfl : x = p.1)
      obtain ⟨_,hh⟩ := h i y
      exact (hh.resolve_left (not_not.mpr hz)).choose_spec
  rw [e]
  apply pi_iInter
  intro i
  apply allP
  exact pull (finiteP hs i).1 (fun z : (X × Baire) × Baire => (z.1,z.1.1,z.2)) (by fun_prop)

private theorem indexedP {A : ℕ → Set X} (h : ∀ i, pi n (A i)) :
    pi n {p : ℕ × X | p.2 ∈ A p.1} := by
  have e : {p : ℕ × X | p.2 ∈ A p.1} =
      ⋃ i : ℕ, {p : ℕ × X | p.1 = i ∧ p.2 ∈ A i} := by
    ext p
    simp
  rw [e]
  apply pi_iUnion
  intro i
  exact conjP (closedP (isClosed_eq continuous_fst continuous_const)) (pull (h i) _ continuous_snd)

private theorem projectedP (s : dom B → B)
    (h : ∀ x, (s x).val.1 = x.val ∧ (s x).val ∈ graph φ)
    (r : Ordinal.{u} → Ordinal.{u} → Prop)
    (mono : ∀ {a b c d}, a ≤ b → r b c → c ≤ d → r a d)
    (hr : ∀ i : ℕ, pi n (extRel fun a b : B => r (code φ (i+1) a) (code φ (i+1) b))) :
    sigma (n+1) (comparison (dom B) (fun i x => code φ (i+1) (s x)) r) := by
  let A := fun i : ℕ => extRel fun a b : B => r (code φ (i+1) a) (code φ (i+1) b)
  let F := {p : (ℕ × X × X) × Baire | ∀ y, ((p.1.2.1,p.2),p.1.2.2,y) ∈ A p.1.1}
  have hF : pi n F := by
    apply allP
    exact pull (indexedP (A := A) hr)
      (fun z : ((ℕ × X × X) × Baire) × Baire =>
        (z.1.1.1,(z.1.1.2.1,z.1.2),z.1.1.2.2,z.2)) (by fun_prop)
  have least (x : dom B) (i : ℕ) (a : B) (ha : a.val.1 = x.val) :
      code φ (i+1) (s x) ≤ code φ (i+1) a :=
    (h x).2.choose_spec i a (ha.trans (h x).1.symm)
  apply (sigma_succ n _).mpr
  refine ⟨F,hF,?_⟩
  ext ⟨i,x,w⟩
  constructor
  · rintro ⟨hx,hw⟩
    let u : dom B := ⟨x,hx⟩
    refine ⟨((i,x,w),(s u).val.2),?_,rfl⟩
    change ∀ y, ((x,(s u).val.2),w,y) ∈ A i
    have ex : (x,(s u).val.2) = (s u).val := Prod.ext (h u).1.symm rfl
    rw [ex]
    intro y
    refine ⟨(s u).property, or_iff_not_imp_left.mpr fun hy => ?_⟩
    have hb : (w,y) ∈ B := not_not.mp hy
    obtain ⟨hw',hh⟩ := hw.resolve_left (not_not.mpr (show w ∈ dom B from ⟨y,hb⟩))
    exact ⟨hb,mono le_rfl hh (least ⟨w,hw'⟩ i ⟨(w,y),hb⟩ rfl)⟩
  · rintro ⟨⟨p,y⟩,hf,hp⟩
    change p = (i,x,w) at hp
    subst p
    change ∀ t, ((x,y),w,t) ∈ A i at hf
    have hb : (x,y) ∈ B := (hf y).choose
    have hx : x ∈ dom B := ⟨y,hb⟩
    refine ⟨hx,or_iff_not_imp_left.mpr fun hw => ?_⟩
    let v' : dom B := ⟨w,not_not.mp hw⟩
    have he : (w,(s v').val.2) = (s v').val := Prod.ext (h v').1.symm rfl
    have ht := hf (s v').val.2
    rw [he] at ht
    obtain ⟨_,hh⟩ := ht
    obtain ⟨_,hc⟩ := hh.resolve_left (not_not.mpr (s v').property)
    exact ⟨v'.property,mono (least ⟨x,hx⟩ i ⟨(x,y),hb⟩ rfl) hc le_rfl⟩

theorem minimize (n : ℕ+) (B : Set (X × Baire)) (φ : ℕ → B → Ordinal.{v})
    (hs : IsGammaScale (pi n) B φ) :
    IsUniformization B (graph φ) ∧ pi n (graph φ) ∧
    ∃ s : dom B → B, (∀ x, (s x).val.1 = x.val ∧ (s x).val ∈ graph φ) ∧
      IsGammaScale (sigma (n+1)) (dom B) (fun i x => code φ (i+1) (s x)) := by
  have hu := uniform hs.1
  have sel (x : dom B) : ∃ z : B, z.val.1 = x.val ∧ z.val ∈ graph φ := by
    obtain ⟨y,hy,_⟩ := hu.2 x x.property
    exact ⟨⟨(x.val,y),hu.1 hy⟩,rfl,hy⟩
  choose s h using sel
  refine ⟨hu,graph_pi hs,s,h,projectedLimit hs.1 s h,?_,?_⟩
  · exact projectedP s h (· ≤ ·) (fun a b c => a.trans (b.trans c)) (fun i => (finiteP hs i).1)
  · exact projectedP s h (· < ·) (fun a b c => lt_of_le_of_lt a (b.trans_le c))
      (fun i => (finiteP hs i).2)

end PC2D1.FND06.MinimizeScale
