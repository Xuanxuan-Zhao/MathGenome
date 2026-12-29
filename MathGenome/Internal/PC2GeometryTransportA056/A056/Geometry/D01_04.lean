import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D01_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFanApprox
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAlexCoordinates
import Batteries.Tactic.OpenPrivate

open Filter Topology
namespace A056.Geometry
open FanVolume
open private actualPair from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAlexCoordinates

theorem alexandrovFenchel {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℕ}
    (hd : Module.finrank ℝ V = m + 2)
    (K L : ConvexBody V) (C : Fin m → ConvexBody V) :
    mixedVolume (Fin.cons K (Fin.cons K C)) * mixedVolume (Fin.cons L (Fin.cons L C)) ≤
      mixedVolume (Fin.cons K (Fin.cons L C)) ^ 2 := by
  obtain ⟨P,U,hP,tP⟩ := GFanApprox.simultaneous (Fin.cons K (Fin.cons L C)) (by omega)
  let X (k : ℕ) := P k 0
  let Y (k : ℕ) := P k (Fin.succ 0)
  let R (k : ℕ) (j : Fin m) := P k j.succ.succ
  have tx : Tendsto X atTop (𝓝 K) := by simpa only [Fin.cons_zero] using tP 0
  have ty : Tendsto Y atTop (𝓝 L) := by
    simpa only [Fin.cons_succ, Fin.cons_zero] using tP (Fin.succ 0)
  have lim {A B : ℕ → ConvexBody V} {D E : ConvexBody V}
      (ta : Tendsto A atTop (𝓝 D)) (tb : Tendsto B atTop (𝓝 E)) :
      Tendsto (fun k => mixedVolume (Fin.cons (A k) (Fin.cons (B k) (R k)))) atTop
        (𝓝 (mixedVolume (Fin.cons D (Fin.cons E C)))) := by
    have t : Tendsto (fun k => (Fin.cons (A k) (Fin.cons (B k) (R k)) :
        Fin (m+2) → ConvexBody V)) atTop (𝓝 (Fin.cons D (Fin.cons E C))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using ta
      | succ i =>
        cases i using Fin.cases with
        | zero => simpa only [Fin.cons_succ, Fin.cons_zero] using tb
        | succ j => simpa only [Fin.cons_succ, R] using tP j.succ.succ
    exact ((continuous_mixedVolume hd).tendsto _).comp t
  refine le_of_tendsto_of_tendsto' ((lim tx tx).mul (lim ty ty)) ((lim tx ty).pow 2) ?_
  intro k
  obtain ⟨hu,h⟩ := hP k
  have ha (i) : Actual (U k) (P k i) := ⟨(h i).1.1, (h i).2⟩
  have hs (i) : supportCoordinates (U k) (P k i) ∈ actualSupportVectors (U k) :=
    ⟨hu.1, P k i, (ha i).1, (ha i).2, rfl⟩
  have hr (j) : Actual (U k) (R k j) := ha j.succ.succ
  obtain ⟨B,⟨hb,_⟩,_⟩ := FanVolume.extension hd (U k) hu
  have q := GAlexCoordinates.inequality hd (U k) hu B hb
    (supportCoordinates (U k) ∘ R k) (fun j => hs j.succ.succ)
    (supportCoordinates (U k) (X k)) (supportCoordinates (U k) (Y k)) (hs (Fin.succ 0))
  have hx : Actual (U k) (X k) := ha 0
  have hy : Actual (U k) (Y k) := ha (Fin.succ 0)
  dsimp only at q
  rw [actualPair hb hx hx hr, actualPair hb hy hy hr, actualPair hb hx hy hr] at q
  exact q

end A056.Geometry
