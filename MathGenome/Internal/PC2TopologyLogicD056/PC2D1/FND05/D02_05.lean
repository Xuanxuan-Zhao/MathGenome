import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ImageModulus
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_03
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.D02_05
open MetricNames CompactData RationalCodes ImageModulus Filter Topology
open private genComp positive from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
open private half from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ImageModulus
noncomputable section
universe u v

theorem images : imagesSpec.{u,v} := ImageModulus.image

private def best (p : ℕ × ℕ → ℕ) (l : ℕ → List ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (p (0,n)) fun j b =>
    code (max (rat b) (rat (p (((l n)[j]?).getD 0,n))))

private theorem bestC {p : ℕ × ℕ → ℕ} {l : ℕ → List ℕ}
    (hp : Computable p) (hl : Computable l) :
    Computable fun n => best p l n (l n).length := by
  have h : Primrec₂ (fun i j => code (max (rat i) (rat j))) :=
    arithmeticTheorem.2.2.2.2.2.1
  exact Computable.nat_rec (h := fun n z => code (max (rat z.2)
    (rat (p (((l n)[z.1]?).getD 0,n))))) (Computable.list_length.comp hl)
    (hp.comp ((Computable.const 0).pair .id))
    (h.to_comp.comp (Computable.snd.comp .snd)
      (hp.comp ((Computable.option_getD (Computable.list_getElem?.comp
        (hl.comp .fst) (Computable.fst.comp .snd)) (.const 0)).pair .fst))).to₂

private theorem maximum {p : ℕ × ℕ → ℕ} {l : ℕ → List ℕ}
    (hp : Computable p) (hl : Computable l) (s : ℕ → ℝ) (y : ℝ)
    (hv : ∀ i, Valid center (fun n => p (i,n)) (s i))
    (hu : ∀ i, s i ≤ y) (hn : ∀ n, ∃ i ∈ l n, dist y (s i) < error n) :
    ComputablePoint center y := by
  refine ⟨_,?_,(bestC hp hl).comp Primrec.succ.to_comp⟩
  intro k
  let n := k+1
  have he (i) : |center (p (i,n)) - s i| < error n := by
    rw [← Real.dist_eq]
    exact hv i n
  have step (j) : center (best p l n (j+1)) =
      max (center (best p l n j)) (center (p (((l n)[j]?).getD 0,n))) := by
    simp [best,center,rat_code]
  have ub (i) : center (p (i,n)) < y + error n := by
    linarith [(abs_lt.mp (he i)).2,hu i]
  have bounds (t) : center (best p l n t) < y + error n ∧
      ∀ j < t, center (p (((l n)[j]?).getD 0,n)) ≤ center (best p l n t) := by
    induction t with
    | zero => exact ⟨ub 0,by simp⟩
    | succ t ih =>
      rw [step]
      refine ⟨max_lt ih.1 (ub _),fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact le_max_of_le_left (ih.2 j h)
      · exact le_max_right ..
  obtain ⟨i,hi,h⟩ := hn n
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hi
  obtain ⟨hup,hlo⟩ := bounds (l n).length
  specialize hlo j hj
  simp only [List.getElem?_eq_getElem hj,Option.getD_some] at hlo
  change dist (center (best p l n (l n).length)) y < error k
  rw [Real.dist_eq,abs_lt]
  rw [Real.dist_eq,abs_lt] at h
  have hh : error n + error n = error k := half k
  constructor <;> linarith [(abs_lt.mp (he (l n)[j])).1,positive n]

private def negCode (i : ℕ) := code (-rat i)
private theorem negC : Computable negCode := arithmeticTheorem.1.to_comp
private theorem negVal (i) : center (negCode i) = -center i := by
  simp [center,negCode,rat_code]

theorem extrema : extremaSpec.{u} := by
  intro X inst a f ha hf
  have hc := (ImageModulus.image a center f ha realTheorem hf).2.2
  have ne : (Set.range f).Nonempty := ⟨_,a 0,rfl⟩
  obtain ⟨y,hy⟩ := hc.exists_isGreatest ne
  obtain ⟨z,hz⟩ := hc.exists_isLeast ne
  obtain ⟨ha,complete,l,hl,hn⟩ := ha
  obtain ⟨e,he⟩ := hf
  obtain ⟨r,hr⟩ := (genComp (Primrec.encode.to_comp.comp hl)).uniform
  obtain ⟨_,_,_,_,_,_,h⟩ := ImageModulus.uniform a center ha realTheorem
  obtain ⟨m,p,hm,hp,_,hv,_,hs⟩ := h f e r l he (fun n => by rw [hr]; exact Part.mem_some _) hn
  refine ⟨⟨y,hy,maximum hp (hl.comp hm) (fun i => f (a i)) y hv
    (fun i => hy.2 (Set.mem_range_self _)) (fun n => (hs n).2.2 ⟨y,hy.1⟩)⟩,z,hz,?_⟩
  have hmz : ComputablePoint center (-z) := by
    apply maximum (negC.comp hp) (hl.comp hm) (fun i => -f (a i)) (-z)
    · intro i n
      rw [negVal,dist_neg_neg]
      exact hv i n
    · exact fun i => neg_le_neg (hz.2 (Set.mem_range_self _))
    · intro n
      obtain ⟨i,hi,hi'⟩ := (hs n).2.2 ⟨z,hz.1⟩
      exact ⟨i,hi,by rw [dist_neg_neg]; exact hi'⟩
  obtain ⟨q,hq,cq⟩ := hmz
  refine ⟨_,?_,negC.comp cq⟩
  intro n
  have hq' := hq n
  rw [negVal,← dist_neg_neg,neg_neg]
  exact hq'

open Oracle
open OracleBlocks (Generated)

private theorem inclusion {x : ℝ} (a : ℕ → Set.Icc (0 : ℝ) x)
    (c : ℕ → ℕ) (hc : Computable c) (ha : ∀ i, center (c i) = (a i).val) :
    ComputableMap a center ∅ Subtype.val := by
  obtain ⟨g,hg,eg⟩ := RealOperations.readName.1
  obtain ⟨d,hd⟩ := (hg.bind (genComp hc)).uniform
  obtain ⟨e,he⟩ := ((Generated.pr _ (Primrec.succ.comp
    (Primrec.nat_mul.comp (.const 2) Primrec.id))).bind Generated.ask).uniform
  obtain ⟨sub,_,hs⟩ := OraclePrograms.substitution
  refine ⟨sub e d,fun y p hp => ⟨fun n => c (p n),?_,?_⟩⟩
  · have hq : computes e (join ∅ (graph p)) (characteristic (graph p)) := by
      intro n
      have h : 2*n+1 ∈ join ∅ (graph p) ↔ n ∈ graph p := by
        simp only [Oracle.join,Set.mem_union,Set.mem_image]
        constructor
        · rintro (⟨i,hi,_⟩|⟨i,hi,h⟩)
          · exact False.elim hi
          · rwa [show n = i by omega]
        · exact fun hn => Or.inr ⟨n,hn,rfl⟩
      simp only [he,Part.bind_some,id_eq,Part.mem_some_iff,characteristic,bit]
      exact congrArg Bool.toNat (decide_eq_decide.mpr h.symm)
    rw [computes,hs _ _ _ _ hq]
    intro n
    simp [hd,eg]
  · intro n
    rw [ha]
    exact hp n

private def clampCode (r : ℕ → ℚ) (i : ℕ) :=
  code (max 0 (min (rat i.unpair.1) (r i.unpair.2)))

private theorem clampC {r : ℕ → ℚ} (hr : Computable fun n => code (r n)) :
    Computable (clampCode r) := by
  have hmax := arithmeticTheorem.2.2.2.2.2.1
  have hmin := arithmeticTheorem.2.2.2.2.2.2.1
  apply (hmax.to_comp.comp (Computable.const (code 0))
    (hmin.to_comp.comp (Primrec.fst.comp Primrec.unpair).to_comp
      (hr.comp (Primrec.snd.comp Primrec.unpair).to_comp))).of_eq
  intro i
  simp [clampCode,rat_code]

theorem counterexample : counterexampleSpec := by
  obtain ⟨r,hr,hmono,hrange,x,hlim,hx,_⟩ := D02_03.specker
  have upper (i) : (r i : ℝ) ≤ x := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop i] with j hj
    exact_mod_cast hmono.monotone hj
  have xpos : 0 < x := by
    have h : 0 < r 1 := lt_of_le_of_lt (hrange 0).1 (hmono (by decide : 0 < 1))
    exact lt_of_lt_of_le (by exact_mod_cast h) (upper 1)
  let c := clampCode r
  have hc := clampC hr
  have formula (i) : center (c i) =
      max 0 (min (center i.unpair.1) (r i.unpair.2 : ℝ)) := by
    simp [center,c,clampCode,rat_code]
  let a : ℕ → Set.Icc (0 : ℝ) x := fun i => ⟨center (c i),by
    rw [formula]
    exact ⟨le_max_left ..,max_le xpos.le ((min_le_right ..).trans (upper _))⟩⟩
  have hd : DenseRange a := by
    apply Metric.denseRange_iff.mpr
    intro y ε hε
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp centersTheorem.1 y.val ε hε
    obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
    refine ⟨Nat.pair i j,?_⟩
    change dist y.val (center (c (Nat.pair i j))) < ε
    rw [formula,Nat.unpair_pair,Real.dist_eq,abs_lt]
    rw [Real.dist_eq,abs_lt] at hi hj
    have low : y.val - ε < max 0 (min (center i) (r j : ℝ)) :=
      lt_max_of_lt_right (lt_min (by linarith) (by linarith [y.property.2]))
    have high : max 0 (min (center i) (r j : ℝ)) < y.val + ε :=
      max_lt (by linarith [y.property.1]) (lt_of_le_of_lt (min_le_left ..) (by linarith))
    constructor <;> linarith
  have pres : Presentation a := by
    obtain ⟨_,d,hdc,hde⟩ := realTheorem
    exact ⟨hd,_,hdc.comp ((hc.comp .fst).pair
      ((hc.comp (Computable.fst.comp .snd)).pair (Computable.snd.comp .snd))),
      fun i j n => hde (c i) (c j) n⟩
  have inc := inclusion a c hc (fun _ => rfl)
  have top : IsGreatest (Set.range (Subtype.val : Set.Icc (0 : ℝ) x → ℝ)) x :=
    ⟨⟨⟨x,xpos.le,le_rfl⟩,rfl⟩,by rintro _ ⟨y,rfl⟩; exact y.property.2⟩
  refine ⟨x,xpos,hx,a,pres,inferInstance,inc,top,?_⟩
  intro h
  obtain ⟨y,hy,cy⟩ := (extrema a Subtype.val h inc).1
  exact hx (hy.unique top ▸ cy)

end
end PC2D1.FND05.D02_05
