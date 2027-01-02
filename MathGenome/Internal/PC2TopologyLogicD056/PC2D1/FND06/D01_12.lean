import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_12
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ScaleLimit
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ScaleOrders
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.D01_12
open PC2D1.FND05.SequenceTrees (Baire)
open Projective ProjectiveScale Spaces D01_01 D01_03 ScaleOrders Filter Set
open private trunc from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.MinimizeScale
universe u v
variable {X : Type u} [TopologicalSpace X] [PolishSpace X]

/-- Reindex the realized coanalytic norms by their positions in the
ambient universe. Equal positions give equal original norms. -/
private theorem base (A : Set X) (ha : pi 1 A) :
    ∃ φ : ℕ → A → Ordinal.{u}, IsGammaScale (pi 1) A φ := by
  obtain ⟨f,lt,le,lim⟩ := C05_08.scale A ha
  let φ := fun i => MinimizeScale.position (fun a : A => f i a.val)
  have weak (i : ℕ) (a b : A) : φ i a ≤ φ i b ↔ f i a.val ≤ f i b.val :=
    MinimizeScale.position_le _ _ _
  have strict (i : ℕ) (a b : A) : φ i a < φ i b ↔ f i a.val < f i b.val := by
    rw [← not_le, weak, not_le]
  have outside (p q : Prop) : (¬p ∨ p ∧ q) ↔ (¬p ∨ q) := by tauto
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro z x c hx hc
    choose k hk using fun i => (hc i).exists
    have stable (i : ℕ) : ∀ᶠ j in atTop, f i (z j).val = f i (z (k i)).val := by
      filter_upwards [hc i] with j hj
      have e := hj.trans (hk i).symm
      exact le_antisymm ((weak i _ _).mp e.le) ((weak i _ _).mp e.ge)
    obtain ⟨y,hy,ht,hb⟩ := lim (fun j => (z j).val) (fun i => f i (z (k i)).val)
      (fun j => (z j).property) stable
    have e := tendsto_nhds_unique ht hx
    subst y
    exact ⟨hy,fun i => ((weak i ⟨x,hy⟩ (z (k i))).mpr (hb i)).trans_eq (hk i)⟩
  · simp only [comparison,weak]
    simpa [outside] using (show pi 1 {p : ℕ × X × X | p.2.1 ∈ A ∧
      (p.2.2 ∉ A ∨ f p.1 p.2.1 ≤ f p.1 p.2.2)} from le.2)
  · simp only [comparison,strict]
    simpa [outside] using (show pi 1 {p : ℕ × X × X | p.2.1 ∈ A ∧
      (p.2.2 ∉ A ∨ f p.1 p.2.1 < f p.1 p.2.2)} from lt.2)

private theorem refined {n : ℕ+} (hs : Scaled.{u,u} n X) (A : Set X)
    (ha : sigma (n+1) A) :
    ∃ φ : ℕ → A → Ordinal.{u}, IsGammaScale (sigma (n+1)) A φ ∧
      ∀ i j, i ≤ j → ∀ p q, φ j p ≤ φ j q → φ i p ≤ φ i q := by
  obtain ⟨B,hB,e⟩ := (sigma_succ n _).mp ha
  have ed : A = dom B := by
    rw [e]
    ext x
    simp [dom,sectionAt,Set.Nonempty]
  obtain ⟨φ,hφ⟩ := hs B hB
  obtain ⟨_,_,s,_,h⟩ := MinimizeScale.minimize n B φ hφ
  rw [ed]
  exact ⟨_,h,fun i j hij p q => trunc (Nat.succ_le_succ hij)⟩

private theorem oddScales (pd : PD) (m : ℕ) (A : Set X) (ha : pi (oddLevel m) A) :
    ∃ φ : ℕ → A → Ordinal.{u}, IsGammaScale (pi (oddLevel m)) A φ := by
  induction m generalizing X with
  | zero => exact base A ha
  | succ m ih =>
    have level : oddLevel (m+1) = oddLevel m + 1 + 1 := by
      apply Subtype.ext
      change 2*(m+1)+1 = 2*m+1+1+1
      omega
    rw [level] at ha ⊢
    obtain ⟨B,hB,e⟩ := (sigma_succ (oddLevel m + 1) Aᶜ).mp ha
    have ed : A = domain Bᶜ := by
      rw [← compl_compl A,e]
      ext x
      simp [domain,Set.mem_image]
    have hs : Scaled.{u,u} (oddLevel m) (X × Baire) := fun D hD => ih D hD
    obtain ⟨φ,hφ,hr⟩ := refined hs Bᶜ hB
    obtain ⟨s,he⟩ := enumeration
    obtain ⟨ψ,ρ,ho,hp,hw,hl⟩ := scaleOrders pd _ Bᶜ φ s he hφ.2.1 hφ.2.2
    rw [ed]
    exact ⟨ρ,scaleLimit _ φ s ψ ρ he hφ.1 hr ho hp,hw,hl⟩

theorem periodicity : Expected.periodicity.{u,v} := by
  intro pd X _ _ m
  have hs : Scaled.{u,u} (oddLevel m) X := fun D hD => oddScales pd m D hD
  have h := projection.{u,v,0,u} (oddLevel m) hs
  refine ⟨⟨?_,fun P => (h.2.1 P).1⟩,h.1,fun P => (h.2.1 P).2⟩
  intro A ha
  obtain ⟨φ,hφ⟩ := oddScales pd m A ha
  borelize X
  have hm : Measurable (fun p : X × X => ((0 : ℕ),p)) := measurable_const.prodMk measurable_id
  exact ⟨⟨φ,hφ⟩,φ 0,pi_preimage _ hm hφ.2.1,pi_preimage _ hm hφ.2.2⟩

theorem projectiveUniformization : Expected.projectiveUniformization.{u,v} := by
  intro pd X _ _ Y _ _ P hp
  obtain ⟨n,hn⟩ := hp
  have h := promotion n hn
  let m := n.val / 2
  have cases' : n+1 = oddLevel m ∨ n+1 = oddLevel m + 1 := by
    by_cases he : n.val % 2 = 0
    · left
      apply Subtype.ext
      change n.val + 1 = 2*(n.val/2)+1
      omega
    · right
      apply Subtype.ext
      change n.val + 1 = 2*(n.val/2)+1+1
      omega
  rcases cases' with e|e
  · rw [e] at h
    obtain ⟨G,hG,hu⟩ := (periodicity.{u,v} pd (X := X) m).1.2 P h.2
    exact ⟨G,⟨_,.inr hG⟩,hu⟩
  · rw [e] at h
    obtain ⟨G,hG,hu⟩ := (periodicity.{u,v} pd (X := X) m).2.2 P h.1
    exact ⟨G,⟨_,.inl hG⟩,hu⟩

end PC2D1.FND06.D01_12
