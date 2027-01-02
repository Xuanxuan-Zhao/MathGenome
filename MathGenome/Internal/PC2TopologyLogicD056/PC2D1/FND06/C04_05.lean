import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OrbitFusion
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SmoothEnvelope
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_03

namespace PC2D1.FND06.C04_05
open EffectiveBases SmoothEnvelope FND05.SequenceTrees
universe u

theorem glimmEffros : Expected.glimmEffros.{u} := by
  intro X _ _ _ _ E hE
  constructor
  · let G := {p : X × X | E.r p.1 p.2}
    have hG : @MeasurableSet _ (borel (X × X)) G := by
      rw [← (inferInstance : BorelSpace (X × X)).measurable_eq]
      exact hE
    obtain ⟨s, hs, f, hf, hb, p, hd, _, he, hc⟩ := presentation G hG
    have : PolishSpace s := hs.polishSpace
    -- Decode the one-coordinate power and pull E back along this bijection.
    let d : Point s → X := fun x => f (x 0)
    have cd : Continuous d := hf.comp (continuous_apply 0)
    have bd : Function.Bijective d := by
      constructor
      · intro x y h
        funext i
        rw [Subsingleton.elim i (0 : Fin 1)]
        exact hb.1 h
      · intro x
        obtain ⟨a, ha⟩ := hb.2 x
        exact ⟨fun _ => a, ha⟩
    let R : Setoid (Point s) :=
      ⟨fun a b => E.r (d a) (d b),
        fun a => E.refl _, fun h => E.symm h, fun h k => E.trans h k⟩
    have hr : basic (some p) (pairs R.r) := he.1
    have hn : basic (some p) (pairs R.r)ᶜ := hc.1
    by_cases eq : envelope (some p) R = R.r
    · left
      obtain ⟨_, _, Z, mZ, bZ, g, mg, hg⟩ := smooth (some p) R hs hd hr
      let e := Equiv.ofBijective d bd
      have mi : Measurable e.symm := by
        apply (cd.measurableEmbedding bd.1).measurable_comp_iff.mp
        change Measurable (e ∘ e.symm)
        rw [e.self_comp_symm]
        exact measurable_id
      refine ⟨Z, mZ, bZ, g ∘ e.symm, mg.comp mi, ?_⟩
      intro x y
      have h : envelope (some p) R (e.symm x) (e.symm y) ↔
          g (e.symm x) = g (e.symm y) := hg _ _
      rw [eq] at h
      change E.r (e (e.symm x)) (e (e.symm y)) ↔ _ at h
      rw [e.apply_symm_apply, e.apply_symm_apply] at h
      exact h
    · right
      obtain ⟨g, cg, ig, hg⟩ := OrbitFusion.reduction (some p) R hs hd hr hn eq
      exact ⟨d ∘ g, cd.comp cg, bd.1.comp ig, hg⟩
  · rintro ⟨⟨Z, mZ, bZ, g, mg, hg⟩, f, cf, _, h⟩
    exact C04_03.not_smooth ⟨Z, mZ, bZ, g ∘ f, mg.comp cf.measurable,
      fun a b => (h a b).trans (hg _ _)⟩

end PC2D1.FND06.C04_05
