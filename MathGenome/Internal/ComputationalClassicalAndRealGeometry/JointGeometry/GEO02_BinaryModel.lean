import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_BinaryModel
import Mathlib.Data.Nat.Size

/-! Binary decision languages and step-counted reductions for GEO-02, D03. -/

namespace JointGeometry.BinaryModel

/- The independent binary-model definitions. -/
abbrev Bits := @Specs.JointGeometry.BinaryModel.Bits
abbrev Language := @Specs.JointGeometry.BinaryModel.Language
abbrev Parser := @Specs.JointGeometry.BinaryModel.Parser
abbrev frameBits := @Specs.JointGeometry.BinaryModel.frameBits
abbrev readBits := @Specs.JointGeometry.BinaryModel.readBits
abbrev encodeNat := @Specs.JointGeometry.BinaryModel.encodeNat
abbrev readNat := @Specs.JointGeometry.BinaryModel.readNat
abbrev encodeInt := @Specs.JointGeometry.BinaryModel.encodeInt
abbrev readInt := @Specs.JointGeometry.BinaryModel.readInt
abbrev encodeRat := @Specs.JointGeometry.BinaryModel.encodeRat
abbrev readRat := @Specs.JointGeometry.BinaryModel.readRat
abbrev encodeSymbol := @Specs.JointGeometry.BinaryModel.encodeSymbol
abbrev readSymbol := @Specs.JointGeometry.BinaryModel.readSymbol
abbrev encodePair := @Specs.JointGeometry.BinaryModel.encodePair
abbrev readPair := @Specs.JointGeometry.BinaryModel.readPair
abbrev encodeList := @Specs.JointGeometry.BinaryModel.encodeList
abbrev readItems := @Specs.JointGeometry.BinaryModel.readItems
abbrev readList := @Specs.JointGeometry.BinaryModel.readList
abbrev WordData := @Specs.JointGeometry.BinaryModel.WordData
noncomputable abbrev WordData.value {n : ℕ} (w : WordData n) :
    Specs.JointGeometry.WordDefs.Word (Fin n) :=
  @Specs.JointGeometry.BinaryModel.WordData.value n w
abbrev encodeWord := @Specs.JointGeometry.BinaryModel.encodeWord
abbrev readWord := @Specs.JointGeometry.BinaryModel.readWord
abbrev ReplacementInput := @Specs.JointGeometry.BinaryModel.ReplacementInput
noncomputable abbrev ReplacementInput.ruleValues (a : ReplacementInput) :
    List (Specs.JointGeometry.WordDefs.Word (Fin a.arity) ×
      Specs.JointGeometry.WordDefs.Word (Fin a.arity)) :=
  @Specs.JointGeometry.BinaryModel.ReplacementInput.ruleValues a
abbrev encodeReplacement := @Specs.JointGeometry.BinaryModel.encodeReplacement
abbrev readReplacement := @Specs.JointGeometry.BinaryModel.readReplacement
abbrev PolynomialData := @Specs.JointGeometry.BinaryModel.PolynomialData
noncomputable abbrev PolynomialData.value {n : ℕ} (p : PolynomialData n) :
    MvPolynomial (Fin n) ℚ :=
  @Specs.JointGeometry.BinaryModel.PolynomialData.value n p
abbrev encodePolynomial := @Specs.JointGeometry.BinaryModel.encodePolynomial
abbrev readPolynomial := @Specs.JointGeometry.BinaryModel.readPolynomial
abbrev IdealInput := @Specs.JointGeometry.BinaryModel.IdealInput
abbrev encodeIdeal := @Specs.JointGeometry.BinaryModel.encodeIdeal
abbrev readIdeal := @Specs.JointGeometry.BinaryModel.readIdeal
abbrev ReplacementInput.Accepts (a : ReplacementInput) : Prop :=
  @Specs.JointGeometry.BinaryModel.ReplacementInput.Accepts a
abbrev ReplacementInput.HasBoundedSides (d : ℕ) (a : ReplacementInput) : Prop :=
  @Specs.JointGeometry.BinaryModel.ReplacementInput.HasBoundedSides d a
abbrev IdealInput.Accepts (a : IdealInput) : Prop :=
  @Specs.JointGeometry.BinaryModel.IdealInput.Accepts a
abbrev replacementLanguage := @Specs.JointGeometry.BinaryModel.replacementLanguage
abbrev boundedReplacementLanguage := @Specs.JointGeometry.BinaryModel.boundedReplacementLanguage
abbrev idealMembershipLanguage := @Specs.JointGeometry.BinaryModel.idealMembershipLanguage
abbrev Symbol := @Specs.JointGeometry.BinaryModel.Symbol
abbrev bitSymbol := @Specs.JointGeometry.BinaryModel.bitSymbol
abbrev Move := @Specs.JointGeometry.BinaryModel.Move
abbrev Move.offset (d : Move) : ℤ :=
  Specs.JointGeometry.BinaryModel.Move.offset d
abbrev Tape := @Specs.JointGeometry.BinaryModel.Tape
abbrev bitCells := @Specs.JointGeometry.BinaryModel.bitCells
abbrev Tape.writeMove {work : ℕ} (t : Tape work) (a : Symbol work) (d : Move) : Tape work :=
  @Specs.JointGeometry.BinaryModel.Tape.writeMove work t a d
abbrev Action := @Specs.JointGeometry.BinaryModel.Action
abbrev Configuration := @Specs.JointGeometry.BinaryModel.Configuration
abbrev Machine := @Specs.JointGeometry.BinaryModel.Machine
abbrev Machine.Cfg {k : ℕ} (m : Machine k) : Type :=
  @Specs.JointGeometry.BinaryModel.Machine.Cfg k m
abbrev Machine.initial {k : ℕ} (m : Machine k) (input : Bits) : m.Cfg :=
  @Specs.JointGeometry.BinaryModel.Machine.initial k m input
abbrev Machine.instruction {k : ℕ} (m : Machine k) (c : m.Cfg) : Action k m.states m.work :=
  @Specs.JointGeometry.BinaryModel.Machine.instruction k m c
abbrev Machine.step {k : ℕ} (m : Machine k) (c : m.Cfg) : Option m.Cfg :=
  @Specs.JointGeometry.BinaryModel.Machine.step k m c
abbrev Machine.run {k : ℕ} (m : Machine k) (c : m.Cfg) : ℕ → m.Cfg :=
  Specs.JointGeometry.BinaryModel.Machine.run m c
abbrev Machine.haltsAt {k : ℕ} (m : Machine k) (input : Bits) (t : ℕ) (answer : Bool) : Prop :=
  @Specs.JointGeometry.BinaryModel.Machine.haltsAt k m input t answer
abbrev Machine.visited (m : Machine 1) (input : Bits) (t : ℕ) : Finset ℤ :=
  @Specs.JointGeometry.BinaryModel.Machine.visited m input t
abbrev DecidesInSpace := @Specs.JointGeometry.BinaryModel.DecidesInSpace
abbrev ExpSpace := @Specs.JointGeometry.BinaryModel.ExpSpace
abbrev Machine.outputsAt {k : ℕ} (m : Machine (k + 2)) (input : Bits) (t : ℕ)
    (output : Bits) : Prop :=
  @Specs.JointGeometry.BinaryModel.Machine.outputsAt k m input t output
abbrev PolyTimeComputable := @Specs.JointGeometry.BinaryModel.PolyTimeComputable
abbrev PolyTimeManyOne := @Specs.JointGeometry.BinaryModel.PolyTimeManyOne
abbrev ExpSpaceHard := @Specs.JointGeometry.BinaryModel.ExpSpaceHard

namespace ReplacementInput
export Specs.JointGeometry.BinaryModel.ReplacementInput (mk arity rules left right)
end ReplacementInput

namespace IdealInput
export Specs.JointGeometry.BinaryModel.IdealInput (mk arity generators query)
end IdealInput

namespace Move
export Specs.JointGeometry.BinaryModel.Move (left stay right)
end Move

namespace Tape
export Specs.JointGeometry.BinaryModel.Tape (mk head cell)
end Tape

namespace Action
export Specs.JointGeometry.BinaryModel.Action (halt next)
end Action

namespace Configuration
export Specs.JointGeometry.BinaryModel.Configuration (mk state tape)
end Configuration

namespace Machine
export Specs.JointGeometry.BinaryModel.Machine (mk states work start transition)
end Machine

/-- A decoder for a self-delimiting code returns its value and the untouched suffix. -/
abbrev ReadsCode {α : Type} (read : Parser α) (encode : α → Bits) : Prop :=
  ∀ a rest, read (encode a ++ rest) = some (a, rest)

theorem readBits_frameBits : ReadsCode readBits frameBits := by
  intro bs rest
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp [frameBits, Specs.JointGeometry.BinaryModel.frameBits, readBits, Specs.JointGeometry.BinaryModel.readBits, ih]

private theorem foldr_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

theorem readNat_encodeNat : ReadsCode readNat encodeNat := by
  intro n rest
  have h := readBits_frameBits n.bits rest
  simp [readNat, Specs.JointGeometry.BinaryModel.readNat, encodeNat, Specs.JointGeometry.BinaryModel.encodeNat, h, foldr_bits]

theorem readInt_encodeInt : ReadsCode readInt encodeInt := by
  intro z rest
  have readN := fun n => readNat_encodeNat n rest
  cases z with
  | ofNat n =>
      simp [readInt, Specs.JointGeometry.BinaryModel.readInt, encodeInt,
        Specs.JointGeometry.BinaryModel.encodeInt, readN]
  | negSucc n =>
      simp [readInt, Specs.JointGeometry.BinaryModel.readInt, encodeInt,
        Specs.JointGeometry.BinaryModel.encodeInt, readN]
      simpa using (Int.negSucc_eq n).symm

theorem readRat_encodeRat : ReadsCode readRat encodeRat := by
  intro q rest
  have hn := readInt_encodeInt q.num (encodeNat q.den ++ rest)
  have hd := readNat_encodeNat q.den rest
  simp [readRat, Specs.JointGeometry.BinaryModel.readRat, encodeRat, Specs.JointGeometry.BinaryModel.encodeRat, List.append_assoc, hn, hd,
    q.den_nz]
  exact q.reduced

theorem readSymbol_encodeSymbol (n : ℕ) : ReadsCode (readSymbol n) encodeSymbol := by
  intro i rest
  have h := readNat_encodeNat i.val rest
  simp [readSymbol, Specs.JointGeometry.BinaryModel.readSymbol, encodeSymbol, Specs.JointGeometry.BinaryModel.encodeSymbol, h, i.isLt]

theorem readPair_encodePair {α β : Type} {r₁ : Parser α} {r₂ : Parser β}
    {e₁ : α → Bits} {e₂ : β → Bits} (h₁ : ReadsCode r₁ e₁) (h₂ : ReadsCode r₂ e₂) :
    ReadsCode (readPair r₁ r₂) (encodePair e₁ e₂) := by
  rintro ⟨a, b⟩ rest
  have ha := h₁ a (e₂ b ++ rest)
  have hb := h₂ b rest
  simp [readPair, Specs.JointGeometry.BinaryModel.readPair, encodePair, Specs.JointGeometry.BinaryModel.encodePair, List.append_assoc, ha, hb]

private theorem readItems_flatMap {α : Type} {read : Parser α} {encode : α → Bits}
    (h : ReadsCode read encode) (as : List α) (rest : Bits) :
    readItems read as.length (as.flatMap encode ++ rest) = some (as, rest) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      have ha := h a (as.flatMap encode ++ rest)
      simp [readItems, Specs.JointGeometry.BinaryModel.readItems, List.append_assoc, ha, ih]

theorem readList_encodeList {α : Type} {read : Parser α} {encode : α → Bits}
    (h : ReadsCode read encode) : ReadsCode (readList read) (encodeList encode) := by
  intro as rest
  have hn := readNat_encodeNat as.length (as.flatMap encode ++ rest)
  simp [readList, Specs.JointGeometry.BinaryModel.readList, encodeList, Specs.JointGeometry.BinaryModel.encodeList, List.append_assoc, hn, readItems_flatMap h]

theorem readWord_encodeWord (n : ℕ) : ReadsCode (readWord n) encodeWord :=
  readList_encodeList (readPair_encodePair (readSymbol_encodeSymbol n) readNat_encodeNat)

theorem readPolynomial_encodePolynomial (n : ℕ) :
    ReadsCode (readPolynomial n) encodePolynomial :=
  readList_encodeList (readPair_encodePair readRat_encodeRat (readWord_encodeWord n))

theorem readReplacement_encodeReplacement : ReadsCode readReplacement encodeReplacement := by
  rintro ⟨n, rules, left, right⟩ rest
  have hw := readWord_encodeWord n
  let rcode := encodeList (encodePair (@encodeWord n) (@encodeWord n)) rules
  have hn := readNat_encodeNat n (rcode ++ (encodeWord left ++ (encodeWord right ++ rest)))
  have hr := readList_encodeList (readPair_encodePair hw hw) rules
    (encodeWord left ++ (encodeWord right ++ rest))
  have hl := hw left (encodeWord right ++ rest)
  have ht := hw right rest
  dsimp only [rcode] at hn
  simp [readReplacement, Specs.JointGeometry.BinaryModel.readReplacement, encodeReplacement, Specs.JointGeometry.BinaryModel.encodeReplacement,
    List.append_assoc, hn, hr, hl, ht]

theorem readIdeal_encodeIdeal : ReadsCode readIdeal encodeIdeal := by
  rintro ⟨n, generators, query⟩ rest
  have hp := readPolynomial_encodePolynomial n
  have hn := readNat_encodeNat n
    (encodeList encodePolynomial generators ++ (encodePolynomial query ++ rest))
  have hg := readList_encodeList hp generators (encodePolynomial query ++ rest)
  have hq := hp query rest
  simp [readIdeal, Specs.JointGeometry.BinaryModel.readIdeal, encodeIdeal, Specs.JointGeometry.BinaryModel.encodeIdeal,
    List.append_assoc, hn, hg, hq]

theorem ReadsCode.prefixFree {α : Type} {r : Parser α} {e : α → Bits}
    (h : ReadsCode r e) {a b : α} {rest : Bits} (he : e a ++ rest = e b) :
    a = b ∧ rest = [] := by
  have ha := h a rest
  have hb := h b []
  rw [he] at ha
  rw [List.append_nil] at hb
  exact Prod.mk.inj (Option.some.inj (ha.symm.trans hb))

theorem ReadsCode.injective {α : Type} {r : Parser α} {e : α → Bits}
    (h : ReadsCode r e) : Function.Injective e := by
  intro a b hab
  exact (h.prefixFree (rest := []) (by simpa using hab)).1

private theorem frameBits_length (xs : Bits) : (frameBits xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp [frameBits, Specs.JointGeometry.BinaryModel.frameBits, ih]
      omega

/-- The framing adds at most a constant factor to the binary payload length. -/
theorem encodeNat_length (n : ℕ) : (encodeNat n).length = 2 * n.size + 1 := by
  rw [encodeNat, Specs.JointGeometry.BinaryModel.encodeNat, frameBits_length, Nat.size_eq_bits_len]

theorem replacementLanguage_encode (a : ReplacementInput) :
    replacementLanguage (encodeReplacement a) ↔ a.Accepts := by
  constructor
  · rintro ⟨b, h, hb⟩
    rwa [readReplacement_encodeReplacement.injective h]
  · exact fun ha => ⟨a, rfl, ha⟩

theorem boundedReplacementLanguage_encode (d : ℕ) (a : ReplacementInput) :
    boundedReplacementLanguage d (encodeReplacement a) ↔ a.HasBoundedSides d ∧ a.Accepts := by
  constructor
  · rintro ⟨b, h, hb⟩
    rwa [readReplacement_encodeReplacement.injective h]
  · exact fun ha => ⟨a, rfl, ha⟩

theorem idealMembershipLanguage_encode (a : IdealInput) :
    idealMembershipLanguage (encodeIdeal a) ↔ a.Accepts := by
  constructor
  · rintro ⟨b, h, hb⟩
    rwa [readIdeal_encodeIdeal.injective h]
  · exact fun ha => ⟨a, rfl, ha⟩

theorem WordData.value_surjective (n : ℕ) : Function.Surjective (@WordData.value n) := by
  intro w
  induction w using Finsupp.induction with
  | zero => exact ⟨[], rfl⟩
  | single_add i a w _ _ ih =>
      obtain ⟨xs, hxs⟩ := ih
      refine ⟨(i, a) :: xs, ?_⟩
      change Finsupp.single i a + WordData.value xs = _
      rw [hxs]

theorem PolynomialData.value_surjective (n : ℕ) :
    Function.Surjective (@PolynomialData.value n) := by
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial w q =>
      obtain ⟨xs, hxs⟩ := WordData.value_surjective n w
      refine ⟨[(q, xs)], ?_⟩
      change MvPolynomial.monomial (WordData.value xs) q + 0 = _
      rw [add_zero, hxs]
  | add p q hp hq =>
      obtain ⟨ps, hps⟩ := hp
      obtain ⟨qs, hqs⟩ := hq
      refine ⟨ps ++ qs, ?_⟩
      simpa [PolynomialData.value, Specs.JointGeometry.BinaryModel.PolynomialData.value] using
        congrArg₂ (· + ·) hps hqs

end JointGeometry.BinaryModel
