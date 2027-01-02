import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_14
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_12
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TestCompression
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.D02_14
open BinaryTrees WordWeight PrefixMachine BoundedRun CylinderWeight
open SequenceTrees (Cantor initial)
open scoped Classical ENat ENNReal
noncomputable section
open private code_pr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.UniversalMachine
open private opened from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CylinderWeight

-- A stage checks a row, program, proposed output and finite running time.
private abbrev Trial := ℕ × BitWord × BitWord × ℕ
private def trial (s : ℕ) : Trial := (Encodable.decode s).getD default
private def valid (e : ℕ) (a : Trial) : Prop :=
  a.2.1.length + a.1 < a.2.2.1.length ∧
  H e (code a.2.1) a.2.2.2 = 1 ∧ V e (code a.2.1) a.2.2.2 = code a.2.2.1

private def stream (e : ℕ) : RequestStream := fun s =>
  if valid e (trial s) then some ((trial s).1, (trial s).2.2.1) else none

private theorem effectiveStream (e : ℕ) : ComputableRequests (stream e) := by
  have p : Primrec (fun a : Trial => a.2.1) := .comp .fst .snd
  have u : Primrec (fun a : Trial => a.2.2.1) := .comp .fst (.comp .snd .snd)
  have run : Primrec (fun a : Trial => (e,code a.2.1,a.2.2.2)) :=
    .pair (.const e) (.pair (code_pr.comp p) (.comp .snd (.comp .snd .snd)))
  have ok : PrimrecPred (valid e) :=
    .and (Primrec.nat_lt.comp (Primrec.nat_add.comp (Primrec.list_length.comp p) .fst)
      (Primrec.list_length.comp u))
      (.and (Primrec.eq.comp (H_pr.comp run) (.const 1))
        (Primrec.eq.comp (V_pr.comp run) (code_pr.comp u)))
  have t : Primrec trial := Primrec.option_getD_default.comp .decode
  apply Primrec.to_comp
  apply (Primrec.ite (ok.comp t) (Primrec.succ.comp (FND04.Pair.pairT_pr.comp
    (.comp .fst t) (code_pr.comp (u.comp t)))) (.const 0)).of_eq
  intro s
  simp only [requestOutput, stream]
  split <;> rfl

private def bad (U : Machine) (b : ℕ) : Set Cantor :=
  {x | ∃ p u : BitWord, u ∈ U.val p ∧ p.length + b < u.length ∧ x ∈ cylinder u}

private theorem badCE (U : Machine) : UniformlyCEOpen (bad U) := by
  obtain ⟨e,he⟩ := U.property.1
  refine ⟨stream e,effectiveStream e,?_⟩
  funext b
  ext x
  constructor
  · rintro ⟨s,u,h,hx⟩
    unfold stream at h
    split at h
    · next hv =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hm : code (trial s).2.2.1 ∈ Register.phi e (code (trial s).2.1) :=
          (EnumConversions.memPhi _ _ _).mpr ⟨(trial s).2.2.2,hv.2⟩
        rw [he,Part.mem_map_iff] at hm
        obtain ⟨v,hv',eq⟩ := hm
        exact ⟨_,_,code_injective eq ▸ hv',hv.1,hx⟩
    · contradiction
  · rintro ⟨p,u,hu,hl,hx⟩
    have hm : code u ∈ Register.phi e (code p) := by
      rw [he,Part.mem_map_iff]
      exact ⟨_,hu,rfl⟩
    obtain ⟨t,ht⟩ := (EnumConversions.memPhi _ _ _).mp hm
    refine ⟨Encodable.encode (b,p,u,t),u,?_,hx⟩
    simp [stream,trial,valid,hl,ht]

private theorem badTest (U : Machine) : MartinLofTest (bad U) := by
  refine ⟨badCE U,fun b => ?_⟩
  let S : Set BitWord := {p | ∃ u : BitWord, u ∈ U.val p ∧ p.length + b < u.length}
  let w : S → BitWord := fun p => Classical.choose p.property
  have hw (p : S) : w p ∈ U.val p.val ∧ p.val.length + b < (w p).length :=
    Classical.choose_spec p.property
  have dom (p : BitWord) (hp : p ∈ S) : (U.val p).Dom :=
    Part.dom_iff_mem.mpr ⟨_,(hw ⟨p,hp⟩).1⟩
  have free : PrefixFree S := fun p hp q hq => U.property.2 p (dom p hp) q (dom q hq)
  have cover : bad U b ⊆ ⋃ p : S, cylinder (w p) := by
    rintro x ⟨p,u,hu,hl,hx⟩
    let i : S := ⟨p,u,hu,hl⟩
    exact Set.mem_iUnion.mpr ⟨i,by rw [Part.mem_unique (hw i).1 hu]; exact hx⟩
  refine (openWeight_mono cover).trans ((subadditive S (fun p => cylinder (w p))
    (fun p => opened _)).trans ?_)
  have term (p : S) : openWeight (cylinder (w p)) ≤ wordWeight p.val * lengthWeight b := by
    rw [single]
    unfold wordWeight lengthWeight
    rw [← pow_add, ← ENNReal.inv_pow, ← ENNReal.inv_pow]
    exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (hw p).2.le)
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [ENNReal.tsum_mul_right, ← D02_12.prefixWeight S free]
  exact mul_le_of_le_one_left' (openWeight_le_one _)

theorem levinSchnorr (U : Machine) (hU : Universal U) (x : Cantor) :
    Random x ↔ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ complexity U (initial x n) + (c : ℕ∞) := by
  constructor
  · intro hr
    have hn : ¬ ∀ b, x ∈ bad U b := fun h => hr ⟨_,badTest U,h⟩
    obtain ⟨b,hb⟩ := not_forall.mp hn
    refine ⟨b,fun n => tsub_le_iff_right.mp ?_⟩
    unfold complexity
    refine le_iInf fun p => le_iInf fun hp => tsub_le_iff_right.mpr ?_
    have hl : n ≤ p.length + b := by
      by_contra! h
      apply hb
      refine ⟨p,initial x n,hp,by simpa [initial] using h,?_⟩
      change initial x (initial x n).length = initial x n
      simp [initial]
    exact_mod_cast hl
  · rintro ⟨c,hc⟩ ⟨G,hG,hx⟩
    obtain ⟨_,_,M,_,_,_,_,_,_,_,_,compress⟩ := TestCompression.compression G hG
    obtain ⟨w,hw⟩ := hU M
    obtain ⟨n,p,_,hlen,hp⟩ := compress x hx (w.length + c + 1) (by omega)
    have hu : initial x n ∈ U.val (w ++ p) := by rw [hw]; exact hp
    have hk : complexity U (initial x n) ≤ ((w ++ p).length : ℕ∞) :=
      iInf_le_of_le (w ++ p) (iInf_le _ hu)
    have h := (hc n).trans (add_le_add_left hk _)
    have : n ≤ (w ++ p).length + c := by exact_mod_cast h
    rw [List.length_append] at this
    omega

end
end PC2D1.FND05.D02_14
