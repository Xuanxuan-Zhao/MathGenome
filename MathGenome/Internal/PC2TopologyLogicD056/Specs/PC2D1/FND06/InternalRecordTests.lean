import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09e1

open JointFoundations.FND02
namespace PC2D1.FND06.InternalRecordTests
open PreExtender TypeRecords LiftData
universe u v
variable {M : Type u} (W : World M)

def elasticCode (n t : M) := W.pair (W.num 5) (W.pair n
  (W.pair (W.pair (W.num 1) (W.num 0)) (W.pair (W.pair (W.num 2) (W.num 0)) t)))

def lowerCode (n m p τ d t : M) := W.pair (W.num 4) (W.pair n (W.pair m (W.pair p
  (W.pair (W.pair (W.num 3) (Internal.pack W m τ d)) (W.pair (W.pair (W.num 1) (W.num 0)) t)))))

structure LocalTests [Nonempty M] : Prop where
  labels : ∀ n, Internal.NatCode W n → ∃! t, Internal.labels W n t
  bounds : ∀ n κ t, Internal.NatCode W n → Domain W κ → Internal.labels W n t →
    inV W t κ ∧ Internal.legal W n κ (elasticCode W n t) ∧ inV W (elasticCode W n t) κ ∧
    ∀ m p τ d, Internal.Inj W n m p → Internal.Record W m τ d → W.r τ κ →
      inV W p κ ∧ inV W (Internal.pack W m τ d) κ ∧
      Internal.legal W n κ (lowerCode W n m p τ d t) ∧ inV W (lowerCode W n m p τ d t) κ ∧
      ∀ b, Internal.Lower W n m p τ d κ b ↔ W.r (lowerCode W n m p τ d t) b
  elastic : ∀ A, Hierarchy W A → ∀ η δ n x κ b, IsOrdinal W.r η →
    Internal.Realizes W A η δ n x κ b →
    (Internal.Elastic W n b ↔ Internal.ElasticClause W A η δ κ n x)
  bodies : ∀ m κ b, Internal.Record W m κ b →
    (∀ n p, Internal.Inj W n m p → ∃ d, {c | W.r c d} = Internal.slots W n m p κ b ∧
      Internal.Record W n κ d) ∧
    ∀ l, Domain W l → W.r l κ ∨ l = κ → ∃ d, {c | W.r c d} = Internal.pr W l m κ b ∧
      Internal.Record W m l d

variable {N : Type v} (U : World N) (j : M ↪ N)

structure Transfer : Prop where
  nat : ∀ n, Internal.NatCode W n ↔ Internal.NatCode U (j n)
  vec : ∀ n x, Internal.Vec W n x ↔ Internal.Vec U (j n) (j x)
  get : ∀ x i y, Internal.Get W x i y ↔ Internal.Get U (j x) (j i) (j y)
  inj : ∀ n m p, Internal.Inj W n m p ↔ Internal.Inj U (j n) (j m) (j p)
  labels : ∀ n t, Internal.labels W n t ↔ Internal.labels U (j n) (j t)
  matching : ∀ n p x z, Internal.Match W n p x z ↔ Internal.Match U (j n) (j p) (j x) (j z)
  rank : ∀ x k, inV W x k ↔ inV U (j x) (j k)
  domain : ∀ k, Domain W k ↔ Domain U (j k)
  pack : ∀ n κ b, j (Internal.pack W n κ b) = Internal.pack U (j n) (j κ) (j b)
  rename : ∀ n κ p l c d, Internal.rename W n κ p l c d ↔
    Internal.rename U (j n) (j κ) (p.map j) (l.map j) (j c) (j d)
  record : ∀ n κ b, Internal.Record W n κ b ↔ Internal.Record U (j n) (j κ) (j b)
  elastic : ∀ n b, Internal.Elastic W n b ↔ Internal.Elastic U (j n) (j b)
  lower : ∀ n m p τ d κ b, Internal.Lower W n m p τ d κ b ↔
    Internal.Lower U (j n) (j m) (j p) (j τ) (j d) (j κ) (j b)
  common : ∀ m κ b, Internal.Record W m κ b → (∀ y, inV U y (j κ) → ∃ x, j x = y) →
    (∀ n p, Internal.Inj W n m p →
      j '' Internal.slots W n m p κ b = Internal.slots U (j n) (j m) (j p) (j κ) (j b)) ∧
    (∀ l, Domain W l → W.r l κ ∨ l = κ →
      j '' Internal.pr W l m κ b = Internal.pr U (j l) (j m) (j κ) (j b)) ∧
    ∀ n d, flat W m κ b n d ↔ flat U (j m) (j κ) (j b) (j n) (j d)

def Expected.tests : Prop :=
  D01_09e1.Expected.available.{u} ∧ D01_09c2.Expected.ranks.{u} ∧
  D01_09c2.Expected.lowerInternal.{u} ∧ D01_09c2.Expected.subtuple.{u} ∧
  D01_09c2.Expected.projection.{u} ∧
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    LocalTests W ∧ ∀ {N : Type v} [Nonempty N] (U : World N), SetTheory.models U.r Core.ZFC →
    ∀ j : M ↪ N, (∀ x z, U.r z (j x) ↔ ∃ y, W.r y x ∧ j y = z) → Transfer W U j

end PC2D1.FND06.InternalRecordTests
