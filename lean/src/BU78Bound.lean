import BU78Paths

namespace Erdos366.SameGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.BatchGate Erdos366.MomentProof Erdos366.CellGate
open Erdos366.WidthRange Erdos366.RingGate Erdos366.CollisionGate
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open scoped Classical Topology
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {β : Type}

/-- A constant independent of G, the prime q, the reserve index j, the
alphabets, all choices made at the cuts and all ambient extensions. -/
def lossFactor (N e : ℕ) (K : ℝ) (S : Finset ℕ) :=
  ((N:ℝ)+1) * (8 + log K) +
    N * (18 + log 2 + 3*log e + 3*log K + primesCost S K) + log K

theorem polylog {G q e : ℕ} (N : ℕ) {K : ℝ} (S : Finset ℕ) (hk : 1 < K)
    (hg : 1 ≤ log G) (hq : log q ≤ 2*(log G)^3) :
    ((N:ℝ)+1) * (3*(log G)^3) + ((N:ℝ)+1) * leafLoss G K +
      N * gateLoss G e q K S + log K ≤ lossFactor N e K S * (log G)^5 := by
  have h1 : 1 ≤ (log G)^5 := one_le_pow₀ hg
  have h2 : (log G)^2 ≤ (log G)^5 := pow_le_pow_right₀ hg (by decide)
  have h3 : (log G)^3 ≤ (log G)^5 := pow_le_pow_right₀ hg (by decide)
  have ext (x : ℝ) (hx : 0 ≤ x) := le_mul_of_one_le_right hx h1
  have k := ext _ (log_nonneg hk.le)
  have w : 0 ≤ primesCost S K := log_nonneg (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) hk.le)
  have leaf : 3*(log G)^3 + leafLoss G K ≤ (8 + log K) * (log G)^5 := by
    unfold leafLoss
    linarith only [k,h1,h2,h3]
  have gate : gateLoss G e q K S ≤
      (18 + log 2 + 3*log e + 3*log K + primesCost S K) * (log G)^5 := by
    unfold gateLoss
    linarith only [h1,h2,h3,hq,k,ext _ w,ext _ (log_natCast_nonneg e),
      ext _ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  unfold lossFactor
  linarith only [k,mul_le_mul_of_nonneg_left leaf (by positivity : (0:ℝ) ≤ (N:ℝ)+1),
    mul_le_mul_of_nonneg_left gate (Nat.cast_nonneg N)]

variable (E : Type) [Field E] [NumberField E]

theorem populated {b : ℕ} {L : Set (Fin b → 𝓞 E)} {g w : ℝ}
    (h : LogPrices E w g L) : Nonempty ↥L := by
  by_contra he
  have : IsEmpty ↥L := not_nonempty_iff.mp he
  have z : Nat.card ↥L = 0 := by simp
  simpa [z] using h.2.1

theorem letter_bound {b : ℕ} {L : Set (Fin b → 𝓞 E)} {g w : ℝ}
    (h : LogPrices E w g L) :
    0 ≤ w + 3*g^3 ∧ ∀ x : L, ∀ i (σ : E →+* ℂ), ‖σ (x.val i)‖ ≤ exp (w + 3*g^3) := by
  have a := h.2.1
  rw [h.2.2.1] at a
  have hb : 0 < b := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z] at a
    norm_num at a
  have hn := populated E h
  let i : Fin b := ⟨0,hb⟩
  obtain ⟨x⟩ := hn
  obtain ⟨σ⟩ := (inferInstance : Nonempty (E →+* ℂ))
  refine ⟨(log_nonneg (le_max_left _ _)).trans (h.2.2.2.1 x.val x.property i σ),?_⟩
  intro y j τ
  exact (le_max_right _ _).trans ((log_le_iff_le_exp (lt_max_of_lt_left zero_lt_one)).mp
    (h.2.2.2.1 y.val y.property j τ))

end
end Erdos366.SameGate
