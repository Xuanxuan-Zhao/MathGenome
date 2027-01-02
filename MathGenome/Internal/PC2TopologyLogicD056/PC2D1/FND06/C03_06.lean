import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_07

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_04
namespace PC2D1.FND06.C03_06
open Cardinal Set
open scoped Ordinal
universe u

theorem bound_conditional : Expected.bound.{u} := by
  intro X t pol A hA ht
  let _ := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hs : Analytic.standardCoanalytic A := ⟨t, pol, rfl, hA⟩
  obtain ⟨_, _, _, _, _, _, _, n, _, _, _, hn, _, hc, _⟩ := C02_08.ranks A hs
  let cut := fun b : Ordinal.{u} => {x | x ∈ A ∧ n x ≤ b}
  have cover : A ⊆ ⋃ b < ω₁, cut b := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨n x, hn x hx, hx, le_rfl⟩
  refine (mk_le_mk_of_subset cover).trans
    (mk_biUnion_le_of_le (Ordinal.card_omega 1).le (aleph0_le_aleph 1) cut ?_)
  intro b hb
  refine le_trans (le_aleph0_iff_set_countable.mpr ?_) (aleph0_le_aleph 1)
  by_contra hu
  obtain ⟨f, hf, hsub⟩ := C03_02.analytic_contains_cantor
    (C02_01.analytic_of_borel (hc b hb).2) hu
  exact ht ⟨f, hf, fun _ hx => (hsub hx).1⟩

theorem countable_conditional : Expected.countable.{u} := by
  intro ad X t pol A hA ht
  let _ := borel X
  have : BorelSpace X := ⟨rfl⟩
  have h₂ : Projective.sigma 2 A := (D01_01.promotion 1 (A := A) (Or.inr hA)).1
  exact ((D01_07.regularity ad A).1 h₂).1.resolve_right ht

theorem constructible_conditional :
    D01_04.Expected.counterexamples.{u} → Expected.constructible.{u} := by
  rintro ⟨P, test, p, h⟩
  refine ⟨P, p, ?_⟩
  intro N inst F hF w hw z hz
  obtain ⟨machine, ident, examples⟩ := h F hF w hw z hz
  refine ⟨machine, ident, ?_⟩
  intro vl
  obtain ⟨S, full, v, a, hv, _, C, _, _, _, thin, _⟩ := examples vl
  obtain ⟨_, _, k, G, ⟨hk, graph, points, code⟩, unc, noCantor⟩ := thin
  refine ⟨S, full, v, hv, k, G, C false, hk, graph, points, ?_, unc, noCantor⟩
  intro x d f g b y hx hd hf hg hb hy
  exact (code x d f g b y hx hd hf hg hb hy).1

end PC2D1.FND06.C03_06

universe v8_closure_13926c07efc8dd76_u0
theorem _root_.«PC2D1».«FND06».«C03_06».«bound» : _root_.«PC2D1».«FND06».«C03_06».«Expected».«bound».{v8_closure_13926c07efc8dd76_u0} :=
  @_root_.«PC2D1».«FND06».«C03_06».«bound_conditional».{v8_closure_13926c07efc8dd76_u0}
theorem _root_.«PC2D1».«FND06».«C03_06».«constructible» : _root_.«PC2D1».«FND06».«C03_06».«Expected».«constructible».{v8_closure_13926c07efc8dd76_u0} :=
  @_root_.«PC2D1».«FND06».«C03_06».«constructible_conditional».{v8_closure_13926c07efc8dd76_u0} (@_root_.«PC2D1».«FND06».«D01_04».«counterexamples».{v8_closure_13926c07efc8dd76_u0})
theorem _root_.«PC2D1».«FND06».«C03_06».«countable» : _root_.«PC2D1».«FND06».«C03_06».«Expected».«countable».{v8_closure_13926c07efc8dd76_u0} :=
  @_root_.«PC2D1».«FND06».«C03_06».«countable_conditional».{v8_closure_13926c07efc8dd76_u0}
