import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_11a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_11

namespace PC2D1.FND06.D03_11a
open Analytic C02_01 Set
universe u v

private theorem unionAnalytic {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {A B : Set X} (h : analytic A) (g : analytic B) : analytic (A ∪ B) := by
  let S : Bool → Set X := fun b => if b then A else B
  have e : A ∪ B = ⋃ b, S b := by ext; simp [S, or_comm]
  rw [e]
  exact analytic_iUnion (by rintro (_ | _); exact g; exact h)

theorem classicalShrink : Expected.classicalShrink.{u,v} := by
  intro X Y _ _ _ _ A D R hA hD hR hc
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let bad : Option ℕ → Set (X × Y)
    | none => A
    | some e => {p | (p.1,e) ∉ D} ∪ {p | (p.1,e,p.2) ∈ R}
  have d (e : ℕ) : analytic {x | (x,e) ∉ D} :=
    analytic_preimage (f := fun x => (x,e)) (measurable_id.prodMk measurable_const)
      (show analytic Dᶜ from hD)
  have ha : ∀ i, analytic (bad i) := by
    rintro (_ | e)
    · exact hA
    · exact unionAnalytic (analytic_preimage measurable_fst (d e))
        (analytic_preimage (f := fun p : X × Y => (p.1,e,p.2))
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) hR)
  have he : (⋂ i, bad i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ h
    obtain ⟨e,hx,hy⟩ := hc x y (mem_iInter.mp h none)
    exact (mem_iInter.mp h (some e) : (x,e) ∉ D ∨ (x,e,y) ∈ R).elim (· hx) hy
  obtain ⟨S,hs,hsub,hem⟩ := C02_05.simultaneousSeparation ha he
  let U (e : ℕ) := Prod.fst '' (S none ∩ (S (some e))ᶜ)
  have sep (e : ℕ) : ∃ B : Set X, MeasurableSet B ∧ U e ⊆ B ∧
      Disjoint B {x | (x,e) ∉ D} := by
    have hu : analytic (U e) :=
      analytic_projection (analytic_of_borel ((hs none).inter (hs (some e)).compl))
    apply C02_02.separation ((standardAnalytic_iff _).mpr hu)
      ((standardAnalytic_iff _).mpr (d e))
    apply disjoint_left.mpr
    rintro _ ⟨p,⟨_,hp⟩,rfl⟩ hn
    exact hp (hsub (some e) (Or.inl hn))
  choose B hb hub hd using sep
  refine ⟨{p | p.1 ∈ B p.2},?_,?_,?_⟩
  · rintro ⟨x,e⟩ hx
    exact Classical.byContradiction fun hn => disjoint_left.mp (hd e) hx hn
  · rw [← @BorelSpace.measurable_eq (X × ℕ) _ _ _]
    have eq : {p : X × ℕ | p.1 ∈ B p.2} = ⋃ e, B e ×ˢ ({e} : Set ℕ) := by
      ext p
      simp
    rw [eq]
    exact MeasurableSet.iUnion fun e => (hb e).prod (measurableSet_singleton e)
  · intro x y h
    have hn : ¬ ∀ e, (x,y) ∈ S (some e) := by
      intro hh
      apply eq_empty_iff_forall_notMem.mp hem (x,y)
      exact mem_iInter.mpr (by rintro (_ | e); exact hsub none h; exact hh e)
    obtain ⟨e,he⟩ := not_forall.mp hn
    exact ⟨e,hub e ⟨(x,y),⟨hsub none h,he⟩,rfl⟩,fun hr => he (hsub (some e) (Or.inr hr))⟩

open FND05 Lightface SequenceTrees C05_01 C05_02 FND04.PairData
noncomputable section
set_option maxHeartbeats 800000

variable {X : Type u} {Y : Type v} {z : Base}

private def enc (c : X → Baire) (p : X × ℕ) : Baire :=
  fun i => pairT p.2 (c p.1 i)

private theorem toCode {c : X → Baire} {D : Set (X × ℕ)} (h : IndexSigma z c D) :
    Presented.SigmaOn z (enc c) D := by
  obtain ⟨P,hp,h⟩ := h
  have t := mapSigma (m := 0) (r := 1) hp
    (fun _ x => one (fstT (x 0 0))) (fun _ x => one (fun i => sndT (x 0 i)))
    (by simp only [oneNum]; exact ((parts z 0 1 0).atIndex (C.const _ 0)).left)
    (by apply combine; intro j; exact C.right (parts z 0 1 0))
  refine ⟨_,t,?_⟩
  rintro ⟨x,e⟩
  simp only [enc,(FND04.Pair.projections _ _).1,(FND04.Pair.projections _ _).2]
  exact h x e

private theorem fromCode {c : X → Baire} {D : Set (X × ℕ)}
    (h : Presented.SigmaOn z (enc c) D) : IndexSigma z c D := by
  obtain ⟨P,hp,h⟩ := h
  refine ⟨_,mapSigma (m := 1) (r := 1) hp (fun _ _ => Fin.elim0)
    (fun a x => one (fun i => pairT (a 0) (x 0 i))) (C.const _ _) ?_,fun x e => h (x,e)⟩
  apply combine
  intro j
  exact (headTail z 0 1).1.lift.pair (parts z 1 1 0)

private theorem valid {X : Type u} [TopologicalSpace X] {E : Presented.Data X}
    (h : FastCodes.Available z E) (i : Fin 2) :
    Sigma11 (m := 0) (r := 2) z (fun _ x => ∃ a, Presented.canonical E a = x i) := by
  have t := FastCodes.sigmaArith (FastCodes.arithmetic z E h .canon .canon).1
  exact mapSigma t (fun _ _ => Fin.elim0) (fun _ x => one (x i))
    (C.const _ _) (combine (x := fun a : Numbers 0 × Reals 2 => one (a.2 i)) fun _ => parts z 0 2 i)

private theorem failure {P : Lightface.Relation 0 2} {Q : Lightface.Relation 1 2}
    {T : Lightface.Relation 1 1} (hp : Sigma11 z P) (hq : Sigma11 z Q) (ht : Sigma11 z T) :
    Sigma11 (m := 1) (r := 0) z (fun a _ => ∃ p q : Baire,
      P Fin.elim0 ![p,q] ∧ ∀ e, T (one (a 0)) (one (fun i => pairT e (p i))) ∨
        Q (one e) ![p,q]) := by
  have t := mapSigma (m := 2) (r := 2) ht (fun a _ => Fin.tail a)
    (fun a x => one (fun i => pairT (a 0) (x 0 i))) (headTail z 1 2).2
    (by apply combine; intro j; exact (headTail z 1 2).1.lift.pair (parts z 2 2 0))
  have q := mapSigma (m := 2) (r := 2) hq (fun a _ => one (a 0)) (fun _ x => x)
    (by simp only [oneNum]; exact (headTail z 1 2).1)
    (combine (x := Prod.snd) fun j => parts z 2 2 j)
  have b := (C05_01.numbers z _).1 ((C05_01.finite z _ _ t q).2)
  have p := mapSigma (m := 1) (r := 2) hp (fun _ _ => Fin.elim0) (fun _ x => x)
    (C.const _ _) (combine (x := Prod.snd) fun j => parts z 1 2 j)
  have s := (C05_01.finite z _ _ p b.2).1
  apply FastCodes.sigmaEq (C05_01.projection z _ (C05_01.projection z _ s))
  intro a x
  rw [show a = one (a 0) from funext fun i => congrArg a (Subsingleton.elim _ _),
    show x = Fin.elim0 from funext fun i => Fin.elim0 i]
  rw [exists_comm]
  simp only [Fin.tail_cons,Fin.cons_zero]
  rfl

theorem effectiveShrink : Expected.effectiveShrink.{u,v} := by
  classical
  intro X Y _ _ z E F he hf A D R
  rintro ⟨P,hp,p⟩ hd ⟨Q,hq,q⟩ hc
  let c := Presented.canonical E
  let d := Presented.canonical F
  let Φ (B : Set (X × ℕ)) := Covers A Bᶜ R
  have hΦ : ∀ B, D03_11.UniformOn z (enc c) B →
      Pi11 z (integers {n | Φ (B n)}) := by
    rintro B ⟨T,ht,t⟩
    have hv := (C05_01.finite z _ _ (valid he 0) (valid hf 1)).1
    have h := failure (C05_01.finite z _ _ hp hv).1 hq ht
    apply FastCodes.sigmaEq h
    intro a _
    constructor
    · rintro ⟨_,_,⟨hu,⟨x,rfl⟩,⟨y,rfl⟩⟩,bad⟩ cov
      obtain ⟨e,hn,hr⟩ := (show Φ (B (a 0)) from cov) x y ((p x y).mpr hu)
      exact (bad e).elim (fun h => hn ((t _ (x,e)).mpr h)) (fun h => hr ((q x e y).mpr h))
    · intro h
      change ¬ Covers A (B (a 0))ᶜ R at h
      unfold Covers at h
      push Not at h
      obtain ⟨x,y,hxy,bad⟩ := h
      refine ⟨c x,d y,⟨(p x y).mp hxy,⟨x,rfl⟩,⟨y,rfl⟩⟩,fun e => ?_⟩
      by_cases hmem : (x,e) ∈ B (a 0)
      · exact Or.inl ((t _ (x,e)).mp hmem)
      · exact Or.inr ((q x e y).mp (bad e hmem))
  have h0 : Φ Dᶜ := by simpa [Φ] using hc
  obtain ⟨B,hs,⟨hb,hb'⟩,hcov⟩ := D03_11.reflection z (enc c) Φ hΦ Dᶜ (toCode hd) h0
  refine ⟨Bᶜ,?_,fromCode hb',by rw [compl_compl]; exact fromCode hb,hcov⟩
  intro p h
  exact Classical.byContradiction fun hn => h (hs hn)

end
end PC2D1.FND06.D03_11a
