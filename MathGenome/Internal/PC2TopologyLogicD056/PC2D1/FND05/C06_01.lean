import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C06_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CertificateSearch

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C06_01
open EffectiveSyntax Enumeration Computable
open FND04.ProofCheck (tester testerPR)
universe u v
variable {L : Language.{u,v}} (S : Signature L)

private def negCode (x : ℕ) := node 7 x (node 4 0 0)
private def copies (x n : ℕ) : ℕ :=
  Nat.rec x (fun _ y => negCode (node 7 x (negCode y))) n

private theorem nodeComp : Computable₂ (node 7) :=
  (Primrec.succ.comp (Primrec₂.natPair.comp (.const 7)
    (Primrec₂.natPair.comp .fst .snd))).to_comp.to₂

private theorem negComp : Computable negCode := nodeComp.comp .id (.const _)

private theorem copiesComp : Computable₂ copies :=
  (Computable.nat_rec (h := fun p q : (ℕ × ℕ) => negCode (node 7 p.1 (negCode q.2)))
    snd fst (negComp.comp (nodeComp.comp (fst.comp fst)
      (negComp.comp (snd.comp snd)))).to₂).to₂

private theorem bounds (x n : ℕ) : x ≤ copies x n ∧ n ≤ copies x n := by
  have lt (a b : ℕ) : b < node 7 a b :=
    Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))
  have hn (a : ℕ) : a < negCode a :=
    Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))
  induction n with
  | zero => exact ⟨le_rfl,Nat.zero_le _⟩
  | succ n ih =>
    have h : copies x n < copies x (n+1) :=
      (hn _).trans ((lt x _).trans (hn _))
    exact ⟨ih.1.trans h.le,Nat.succ_le_of_lt (lt_of_le_of_lt ih.2 h)⟩

private def pad (s : L.Sentence) : ℕ → L.Sentence
  | 0 => s
  | n+1 => s ⊓ pad s n

private theorem code_pad (s : L.Sentence) (n : ℕ) :
    sent S (pad s n) = copies (sent S s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change negCode (node 7 (sent S s) (negCode (sent S (pad s n)))) = _
    rw [ih]
    rfl

private theorem models_pad (T : L.Theory) (s : L.Sentence) (n : ℕ) :
    T ⊨ᵇ pad s n ↔ T ⊨ᵇ s := by
  simp only [Theory.models_sentence_iff]
  apply forall_congr'
  intro M
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,Sentence.realize_inf,ih,and_self]

private def scan (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (p 0) (fun i b => b || p (i+1)) n

private theorem scan_spec (p : ℕ → Bool) (n : ℕ) :
    scan p n = true ↔ ∃ i ≤ n, p i = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    change (scan p n || p (n+1)) = true ↔ _
    rw [Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,Nat.le_succ_of_le hi,e⟩
      · exact ⟨_,le_rfl,e⟩
    · rintro ⟨i,hi,e⟩
      rcases Nat.eq_or_lt_of_le hi with rfl|h
      · exact .inr e
      · exact .inl ⟨i,Nat.le_of_lt_succ h,e⟩

private theorem scanComp {α : Type} [Primcodable α] {p : α → ℕ → Bool} {f : α → ℕ}
    (hf : Computable f) (hp : Computable₂ p) : Computable fun x => scan (p x) (f x) :=
  Computable.nat_rec (h := fun x q => q.2 || p x (q.1+1)) hf (hp.comp .id (.const 0))
    (Primrec.or.to_comp.comp (snd.comp snd)
      (hp.comp fst (Primrec.succ.to_comp.comp (fst.comp snd)))).to₂

private def axioms (r : FND04.PRScheme 2) : L.Theory :=
  {t | ∃ (s : L.Sentence) (n : ℕ), tester r (sent S s) n = 1 ∧ pad s n = t}

private theorem decideAxioms (r : FND04.PRScheme 2) :
    DecidableSet (sent S '' axioms S r) := by
  obtain ⟨_,_,b,_,_,hb,_,_,bs⟩ := tests S
  let trial (x y n : ℕ) := b y && (tester r y n == 1) && (copies y n == x)
  let check (x : ℕ) := scan (fun y => scan (trial x y) x) x
  have hc : Computable check := by
    apply scanComp (p := fun x y => scan (trial x y) x) Computable.id
    apply Computable.to₂ (f := fun q : ℕ × ℕ => scan (trial q.1 q.2) q.1)
    apply scanComp (p := fun q : ℕ × ℕ => trial q.1 q.2) fst
    have y : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) := snd.comp fst
    exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (hb.comp y)
      (Primrec.beq.to_comp.comp ((testerPR r).to_comp.comp y snd) (.const 1)))
      (Primrec.beq.to_comp.comp (copiesComp.comp y snd) (fst.comp fst))).to₂
  have he (x) : check x = true ↔ x ∈ sent S '' axioms S r := by
    simp only [check,scan_spec,trial,Bool.and_eq_true,bs,beq_iff_eq]
    constructor
    · rintro ⟨_,_,n,_,⟨⟨s,rfl⟩,h⟩,e⟩
      exact ⟨_,⟨s,n,h,rfl⟩,(code_pad S s n).trans e⟩
    · rintro ⟨_,⟨s,n,h,rfl⟩,rfl⟩
      rw [code_pad]
      have bd := bounds (sent S s) n
      exact ⟨_,bd.1,n,bd.2,⟨⟨s,rfl⟩,h⟩,rfl⟩
  refine ⟨_,Computable.cond hc (.const 1) (.const 0),fun x => ⟨?_,?_⟩⟩
  · intro hx
    simp [(he x).mpr hx]
  · intro hx
    simp [Bool.eq_false_iff.mpr (mt (he x).mp hx)]

private theorem reaxiomatize (T : L.Theory) (cl : T = cn T) (ce : CE (sent S '' T)) :
    ∃ D : L.Theory, DecidableSet (sent S '' D) ∧ T = cn D := by
  obtain ⟨r,_,_,hr,_⟩ := CertificateSearch.certificates S T ce
  refine ⟨_,decideAxioms S r,Set.ext fun s => ?_⟩
  constructor
  · intro hs
    obtain ⟨n,hn⟩ := (hr s).mp hs
    exact (models_pad _ s n).mp (Theory.models_sentence_of_mem ⟨s,n,hn,rfl⟩)
  · intro hs
    rw [cl]
    apply Theory.models_of_models_theory (T' := axioms S r) _ hs
    rintro _ ⟨t,n,h,rfl⟩
    exact (models_pad T t n).mpr (Theory.models_sentence_of_mem ((hr t).mpr ⟨n,h⟩))

private theorem decideComplete (T : L.Theory) (con : ∀ s ∈ T, s.not ∉ T)
    (full : ∀ s : L.Sentence, s ∈ T ∨ s.not ∈ T) (ce : CE (sent S '' T)) :
    DecidableSet (sent S '' T) := by
  obtain ⟨_,_,b,_,_,hb,_,_,bs⟩ := tests S
  obtain ⟨t,ht⟩ : T.Nonempty := (full ⊥).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  -- Invalid inputs belong to the complement, so send them to a fixed member.
  let f (x : ℕ) := bif b x then negCode x else sent S t
  have hf : Computable f := Computable.cond hb negComp (.const _)
  have mem (s : L.Sentence) : sent S s ∈ sent S '' T ↔ s ∈ T :=
    (coding S).2.2.1.mem_set_image
  have e : (sent S '' T)ᶜ = f ⁻¹' (sent S '' T) := by
    ext x
    change x ∉ sent S '' T ↔ f x ∈ sent S '' T
    by_cases h : x ∈ Set.range (sent S)
    · obtain ⟨s,rfl⟩ := h
      have eq : f (sent S s) = sent S s.not := by
        unfold f
        rw [(bs _).mpr ⟨s,rfl⟩]
        rfl
      rw [eq,mem,mem]
      exact ⟨fun hn => (full s).resolve_left hn,fun hn hs => con s hs hn⟩
    · have hn : b x = false := Bool.eq_false_iff.mpr (mt (bs x).mp h)
      have eq : f x = sent S t := by simp [f,hn]
      rw [eq,mem]
      exact iff_of_true (fun ⟨s,_,hs⟩ => h ⟨s,hs⟩) ht
  refine (C02_01.decisions.2.2 _).mpr ⟨ce,?_⟩
  rw [e]
  exact C02_01.operations.2.1 f hf _ ce

theorem craig : Spec.craig := by
  intro L S T cl
  refine ⟨⟨fun h => ⟨T,h,cl⟩,?_⟩,⟨reaxiomatize S T cl,?_⟩,decideComplete S T⟩
  · rintro ⟨B,h,rfl⟩
    exact CertificateSearch.search S B h
  · rintro ⟨D,h,rfl⟩
    exact CertificateSearch.search S D ((C02_01.decisions.2.2 _).mp h).1

end PC2D1.FND05.C06_01
