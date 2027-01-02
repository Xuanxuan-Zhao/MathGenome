import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Woodin
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SeedOrdinal

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u w
namespace PC2D1.FND06.Woodin

namespace API
abbrev StrongBelow := @PC2D1.FND06.Woodin.StrongBelow
abbrev IsWoodin := @PC2D1.FND06.Woodin.IsWoodin
end API

theorem interpretation : Expected.interpretation.{u,w} := by
  intro V _ B U Z E H α h rank
  obtain ⟨D,e,hD,⟨_,segment⟩,height,power,trace⟩ := h
  obtain ⟨fr,build⟩ := classUltrapower.{u,w} U Z E.toShort E.graph E.codes
  obtain ⟨L,codes⟩ := build rank
  obtain ⟨c,j,hc,hj,elem,_⟩ := L.embedding
  obtain ⟨I,seeds⟩ := SeedOrdinal.seeds fr E.toShort rank c j hc hj
  let N := name E.toShort rank
  let R := edge E.toShort rank
  have image (x : Rep B) (q : V) : InImage E.toShort x q ↔ R (N x) (j q) := by
    constructor
    · intro hx
      let a : B.Lg := ⟨B.κ,B.lt⟩
      rw [hj q a]
      exact (L.member _ _).mpr (hx _ (hc q) a)
    · intro hx f hf a
      apply (L.member x (f,a)).mp
      have eq : name E.toShort rank (f,a) = j q := by
        rw [hj q a]
        apply (L.equal _ _).mpr
        apply (eqIff fr E.toShort _ _).mpr
        apply (bigTrue E.toShort).mono
        intro t _
        exact (hf (t a)).trans (hc q (t a)).symm
      rw [eq]
      exact hx
  have members (x : Rep B) (P : Below B.r α → Prop)
      (hx : ∀ y, atom E.toShort B.s y x ↔ ∃ i, P i ∧ atom E.toShort Eq y (e i)) :
      ∀ y, R y (N x) ↔ ∃ i, P i ∧ y = N (e i) := by
    rintro ⟨_,y,rfl⟩
    change edge E.toShort rank (name E.toShort rank y) (name E.toShort rank x) ↔
      ∃ i, P i ∧ name E.toShort rank y = name E.toShort rank (e i)
    simp only [L.member, L.equal, hx]
  refine ⟨codes,j,I,D,N ∘ e,?_,seeds,hD,fun i => members (e i)
    (fun k => B.r k.val i.val) (segment i),fun i => (image _ _).mp (height i),?_,
    fun i => (image _ _).symm.trans (trace i)⟩
  · rw [← U.rel]
    exact elem
  · intro ξ hξ X hX
    obtain ⟨x,hx⟩ := power ξ hξ X hX
    exact ⟨N x,members x (fun i => B.r i.val X) hx⟩

end PC2D1.FND06.Woodin
