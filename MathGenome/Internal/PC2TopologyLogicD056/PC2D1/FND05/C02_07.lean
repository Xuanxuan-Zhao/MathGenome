import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02

namespace PC2D1.FND05.C02_07
open Enumeration Register

private theorem selfDomain {p : ℕ → Part ℕ} (hp : Partrec p) :
    ∃ d : ℕ → ℕ, Computable d ∧ ∀ x z, z ∈ W (d x) ↔ x ∈ K ∧ z ∈ p (d x) := by
  let test := fun (z y : ℕ) => if z = y then some 0 else (none : Option ℕ)
  have ct : Computable₂ test :=
    (Primrec.ite (Primrec.eq.comp .fst .snd) (.const (some 0)) (.const none)).to_comp
  let g := fun i z => (p i).bind (fun y => Part.ofOption (test z y))
  have cg : Partrec₂ g :=
    (hp.comp (Computable.fst (β := ℕ))).bind
      (g := fun (q : ℕ × ℕ) y => Part.ofOption (test q.2 y))
      (ct.comp (Computable.snd.comp .fst) .snd).ofOption
  let F := fun x i z => (phi x x).bind (fun _ => g i z)
  have cF : Partrec (fun q : ℕ × ℕ × ℕ => F q.1 q.2.1 q.2.2) :=
    (C01_06.universal.comp Computable.fst Computable.fst).bind
      (g := fun (q : ℕ × ℕ × ℕ) _ => g q.2.1 q.2.2)
      (cg.comp (Computable.fst.comp (Computable.snd.comp .fst))
        (Computable.snd.comp (Computable.snd.comp .fst)))
  obtain ⟨d, cd, hd⟩ := C01_07.selfReference C01_06.acceptable F cF
  refine ⟨d, cd, fun x z => ?_⟩
  change (phi (d x) z).Dom ↔ (phi x x).Dom ∧ _
  rw [hd]
  simp only [F, g, Part.dom_iff_mem, Part.mem_bind_iff, Part.mem_ofOption]
  constructor
  · rintro ⟨v, w, hw, y, hy, hv⟩
    have e : z = y := by
      by_contra h
      simp [test, h] at hv
    exact ⟨⟨w, hw⟩, e.symm ▸ hy⟩
  · rintro ⟨⟨w, hw⟩, hz⟩
    exact ⟨0, w, hw, z, hz, by simp [test]⟩

private theorem reduceDiagonal {A : Set ℕ} (h : Productive Aᶜ) : ManyOne K A := by
  obtain ⟨p, cp, prod⟩ := h
  obtain ⟨d, cd, hd⟩ := selfDomain cp
  -- Divergence would itself put this index in the promise domain.
  have total (x : ℕ) : (p (d x)).Dom := by
    by_contra hn
    have sub : W (d x) ⊆ Aᶜ := by
      intro z hz
      exact (hn (Part.dom_iff_mem.mpr ⟨z, ((hd x z).mp hz).2⟩)).elim
    obtain ⟨y, hy, _⟩ := prod _ sub
    exact hn (Part.dom_iff_mem.mpr ⟨y, hy⟩)
  let f := fun x => (p (d x)).get (total x)
  have hf (x) : f x ∈ p (d x) := Part.get_mem _
  refine ⟨f, (cp.comp cd).of_eq (fun x => Part.eq_some_iff.mpr (hf x)), ?_⟩
  intro x
  constructor
  · intro hx
    by_contra ha
    have sub : W (d x) ⊆ Aᶜ := by
      intro z hz
      rw [Part.mem_unique ((hd x z).mp hz).2 (hf x)]
      exact ha
    obtain ⟨y, hy, _, hout⟩ := prod _ sub
    exact hout ((hd x y).mpr ⟨hx, hy⟩)
  · intro ha
    by_contra hx
    have sub : W (d x) ⊆ Aᶜ := fun z hz => (hx ((hd x z).mp hz).1).elim
    obtain ⟨y, hy, hnot, _⟩ := prod _ sub
    exact hnot ((Part.mem_unique (hf x) hy) ▸ ha)

private theorem productiveComplement {A : Set ℕ} (h : ManyOne K A) : Productive Aᶜ := by
  obtain ⟨f, cf, red⟩ := h
  obtain ⟨i, hi⟩ := C01_06.acceptable.1 _ cf.partrec
  obtain ⟨t, _, ct, _, pre⟩ := C02_01.operations.1
  let b := t i
  have cb : Computable b := ct.comp (.const i) .id
  have hb (e : ℕ) : W (b e) = f ⁻¹' W e :=
    (pre i e f (fun x => congrFun hi x)).1
  refine ⟨_, (cf.comp cb).partrec, fun e sub => ?_⟩
  have diag : b e ∈ K ↔ f (b e) ∈ W e := by
    change b e ∈ W (b e) ↔ _
    rw [hb]
    rfl
  have out : f (b e) ∉ W e :=
    fun he => sub he ((red _).mp (diag.mpr he))
  exact ⟨f (b e), Part.mem_some _, fun ha => out (diag.mp ((red _).mpr ha)), out⟩

theorem creativeIffComplete : Spec.creativeIffComplete := by
  intro A hA
  have complete : OneOneComplete K := C02_02.diagonal.1
  constructor
  · intro h
    obtain ⟨f, cf, hf⟩ := reduceDiagonal h.2
    refine ⟨hA, fun B hB => ?_⟩
    obtain ⟨g, ⟨cg, hg⟩, _⟩ := complete.2 B hB
    exact ⟨f ∘ g, cf.comp cg, fun x => (hg x).trans (hf (g x))⟩
  · intro h
    exact ⟨hA, productiveComplement (h.2 K complete.1)⟩

end PC2D1.FND05.C02_07
