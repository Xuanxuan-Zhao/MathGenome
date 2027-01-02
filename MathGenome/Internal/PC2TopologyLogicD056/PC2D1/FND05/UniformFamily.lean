import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.UniformFamily
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Acceptable
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Pair

namespace PC2D1.FND05.UniformFamily
open FND04.PairData FND04.Pair

theorem indices : Spec.indices := by
  intro ψ hψ G hG
  obtain ⟨b, hb⟩ := hψ.1 (fun u => G (fstT u) (sndT u))
    (hG.comp fstT_pr.to_comp sndT_pr.to_comp)
  obtain ⟨s, hs, he⟩ := hψ.2.2
  refine ⟨s b, hs.comp (.const b) .id, ?_⟩
  intro a x
  rw [he, hb]
  exact congrArg₂ G (projections a x).1 (projections a x).2

theorem translation : Spec.translation := by
  intro ψ φ hψ hφ
  exact indices hψ φ hφ.2.1

theorem selfReference : Spec.selfReference := by
  intro ψ hψ F hF
  -- The first input u packs z and a. Evaluate ψ z u strictly before calling F.
  let G := fun u x => (ψ (fstT u) u).bind fun i => F (sndT u) i x
  have hG : Partrec₂ G := by
    have he : Partrec (fun q : ℕ × ℕ => ψ (fstT q.1) q.1) :=
      hψ.2.1.comp (fstT_pr.to_comp.comp .fst) .fst
    refine Partrec.bind (g := fun q i => F (sndT q.1) i q.2) he ?_
    exact hF.comp ((sndT_pr.to_comp.comp (Computable.fst.comp .fst)).pair
      (Computable.snd.pair (Computable.snd.comp .fst)))
  obtain ⟨d, hd, hdG⟩ := indices hψ G hG
  obtain ⟨b, hb⟩ := hψ.1 (fun u => Part.some (d u)) hd
  refine ⟨fun a => d (pairT b a), hd.comp (pairT_pr.to_comp.comp (.const b) .id), ?_⟩
  intro a x
  rw [hdG]
  unfold G
  rw [(projections b a).1, (projections b a).2, hb]
  simp only [Part.bind_some]

end PC2D1.FND05.UniformFamily
