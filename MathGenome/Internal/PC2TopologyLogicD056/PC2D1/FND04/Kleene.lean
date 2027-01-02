import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Kleene
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Pair

namespace PC2D1.FND04.Kleene
open Nat.Partrec (Code)
open PairData Encodable

def decodeIndex := program
def applyIndex := app

theorem decoding : Spec.decoding := by
  have h (e : ℕ) : program e = Denumerable.ofNat Code e := by
    simp [program, Denumerable.decode_eq_ofNat]
  exact ⟨(Primrec.ofNat Code).of_eq fun e => (h e).symm,
    fun e => by rw [h, Denumerable.decode_eq_ofNat],
    fun c => by rw [h, Denumerable.ofNat_encode]⟩

theorem universal : Spec.universal :=
  Code.eval_part.comp (decoding.1.to_comp.comp .fst) .snd

theorem representation : Spec.representation := by
  intro f
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
    exact ⟨encode c, by funext x; rw [app, decoding.2.2, hc]⟩
  · rintro ⟨e, rfl⟩
    exact Code.eval_part.comp (.const (program e)) .id

theorem specialization : Spec.specialization := by
  have hr : Partrec₂ (fun a b => Part.some (pairT a b)) :=
    Pair.pairT_pr.to_comp.partrec₂
  obtain ⟨r, er⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hr)
  obtain ⟨curry, hc, ec⟩ := Code.smn
  let s := fun e a => encode (curry ((program e).comp r) a)
  have hs : Computable₂ s :=
    Computable.encode.comp (hc.comp
      ((Code.primrec₂_comp.comp (decoding.1.comp Primrec.fst) (.const r)).to_comp) .snd)
  refine ⟨s, hs, fun e a b => ?_⟩
  have h : app (s e a) b = app e (pairT a b) := by
    unfold s app
    rw [decoding.2.2, ec, Code.eval, er]
    simp [Nat.unpaired]
    exact Part.bind_some _ _
  rw [h]
  exact ⟨rfl, Iff.rfl, fun _ => Iff.rfl⟩

private theorem readTuple : ∀ n : ℕ, ∃ d : ℕ → Fin n → ℕ, Primrec d ∧
    ∀ a : Fin n → ℕ, d (tupleT (List.ofFn a)) = a
  | 0 => ⟨fun _ => Fin.elim0, .const _, fun _ => funext fun i => Fin.elim0 i⟩
  | 1 => by
    refine ⟨fun u _ => u, Primrec.fin_curry.mpr Primrec.fst, fun a => ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi, List.ofFn_succ, tupleT]
  | n+2 => by
    obtain ⟨d, hd, ed⟩ := readTuple (n+1)
    let f (u : ℕ) : Fin (n+2) → ℕ := Fin.cons (fstT u) (d (sndT u))
    refine ⟨f, Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr ?_).swap, fun a => ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [f] using Pair.fstT_pr
      · simpa [f] using (show Primrec (fun u => d (sndT u) j) from
          Primrec.fin_app.comp (hd.comp Pair.sndT_pr) (.const j))
    · let t := fun i : Fin (n+1) => a i.succ
      have ha : tupleT (List.ofFn a) = pairT (a 0) (tupleT (List.ofFn t)) := by
        simp [t, List.ofFn_succ, tupleT]
      unfold f
      rw [ha, (Pair.projections _ _).1, (Pair.projections _ _).2, ed]
      funext i
      exact Fin.cases (by simp) (fun j => by simp [t]) i

theorem abstraction : Spec.abstraction := by
  intro n H hH
  obtain ⟨d, hd, ed⟩ := readTuple n
  have h : Partrec (fun u => H (d (fstT u)) (sndT u)) :=
    hH.comp (hd.comp Pair.fstT_pr).to_comp Pair.sndT_pr.to_comp
  obtain ⟨e, he⟩ := (representation _).mp h
  obtain ⟨s, hs, es⟩ := specialization
  have ht : Primrec (fun a : Fin n → ℕ => tupleT (List.ofFn a)) :=
    Pair.primitive.2.2.2.2.2.1.comp
      (Primrec.list_ofFn (f := fun i (a : Fin n → ℕ) => a i)
        fun i => Primrec.fin_app.comp .id (.const i))
  refine ⟨s e, hs.comp (.const e) .id, hs.comp (.const e) ht.to_comp, fun a b => ?_⟩
  rw [(es _ _ _).1, he]
  simp only [(Pair.projections _ _).1, (Pair.projections _ _).2, ed]

end PC2D1.FND04.Kleene
